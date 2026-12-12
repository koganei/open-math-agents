import Board433
import CubeOutput
namespace PathExtension.PlanarCube.Writer
open Turing BoundedRows WordOps UnaryOps
open BoardAccess (Data input pins ord numPaths picked pickedAt edge_picked pathCountAt dimAt
  present marked mask fieldTest colorNat colorAt identity free_cell)
open WordProgram (uniform)

def side (d : Data) := d.n+(pins d).length*4
abbrev total (d : Data) := side d+side d
def number (d : Data) : Vertex (pins d).toFinset ≃ Fin (side d) :=
  (Equiv.sumCongr (Equiv.refl _) (((ord d).prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv)).trans finSumFinEquiv

instance {n} (G M : Board n) : DecidableRel (joined G M) := by
  intro u v
  cases u <;> cases v <;> simp only [joined,inside,adjacent] <;> infer_instance

noncomputable def sideAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => side (s c)) :=
  add (dimAt S) (mul (pathCountAt S) (constNat e 4))

noncomputable def totalAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => total (s c)) :=
  add (sideAt S) (sideAt S)

theorem core_number (d : Data) (i : Fin d.n) : (number d (.inl i)).val=i.val := rfl
theorem pin_number (d : Data) (s : ↥(pins d).toFinset) (k : Fin 4) :
    (number d (.inr (s,k))).val=d.n+(k.val+4*(ord d s).val) := rfl

def position (d : Data) (u : ℕ) := (u-d.n)/4
def port (d : Data) (u : ℕ) := (u-d.n)%4
def endpoint (d : Data) (u : ℕ) := picked d (position d u)

theorem pin_position (d : Data) (s : ↥(pins d).toFinset) (k : Fin 4) :
    position d (number d (.inr (s,k))).val=(ord d s).val := by
  rw [position,pin_number]; omega

theorem pin_port (d : Data) (s : ↥(pins d).toFinset) (k : Fin 4) :
    port d (number d (.inr (s,k))).val=k.val := by
  rw [port,pin_number]; omega

theorem pin_endpoints (d : Data) (s : ↥(pins d).toFinset) (k : Fin 4) :
    endpoint d (number d (.inr (s,k))).val / d.n=s.val.1.val ∧
    endpoint d (number d (.inr (s,k))).val % d.n=s.val.2.val := by
  rw [endpoint,pin_position,edge_picked]
  have h := finProdFinEquiv.symm_apply_apply s.val
  exact ⟨congrArg (fun p : Edge d.n => p.1.val) h,congrArg (fun p : Edge d.n => p.2.val) h⟩

/-- The local left-to-right adjacency bit, written on natural-number coordinates. -/
def oriented (d : Data) (u v : ℕ) : Bool :=
  if u<d.n then
    if v<d.n then present d (v+d.n*u) && !BoardAccess.marked d (v+d.n*u)
    else decide (u=endpoint d v/d.n ∧ port d v=1)
  else if v<d.n then decide (v=endpoint d u%d.n ∧ port d u=0)
    else decide (position d u=position d v ∧ port d u≠port d v ∧ ¬(port d u=0 ∧ port d v=1))

def rawAdj (d : Data) (u v : ℕ) : Bool :=
  if u<side d then
    if v<side d then false else oriented d u (v-side d)
  else if v<side d then oriented d v (u-side d) else false

theorem oriented_correct (d : Data) (u v : Vertex (pins d).toFinset) :
    oriented d (number d u).val (number d v).val=true ↔ joined (sourceBoard d.table) (pins d).toFinset u v := by
  have outside (s : ↥(pins d).toFinset) (k : Fin 4) : ¬ (number d (.inr (s,k))).val<d.n := by rw [pin_number]; omega
  cases u with
  | inl i => cases v with
    | inl j =>
      rw [oriented,core_number,core_number,if_pos i.isLt,if_pos j.isLt]
      exact free_cell d i j
    | inr p =>
      obtain ⟨s,k⟩ := p
      rw [oriented,core_number,if_pos i.isLt,if_neg (outside _ _),(pin_endpoints d s k).1,pin_port,decide_eq_true_eq]
      change (i.val=s.val.1.val ∧ k.val=1) ↔ i=s.val.1 ∧ k=1
      simp only [Fin.ext_iff]
      rfl
  | inr p =>
    obtain ⟨s,k⟩ := p
    cases v with
    | inl j =>
      rw [oriented,core_number,if_neg (outside _ _),if_pos j.isLt,(pin_endpoints d s k).2,pin_port,decide_eq_true_eq]
      change (j.val=s.val.2.val ∧ k.val=0) ↔ j=s.val.2 ∧ k=0
      simp only [Fin.ext_iff]
      rfl
    | inr q =>
      obtain ⟨t,l⟩ := q
      rw [oriented,if_neg (outside _ _),if_neg (outside _ _),pin_position,pin_position,pin_port,pin_port,decide_eq_true_eq]
      change ((ord d s).val=(ord d t).val ∧ k.val≠l.val ∧ ¬(k.val=0 ∧ l.val=1)) ↔ s=t ∧ inside k l
      have st : (ord d s).val=(ord d t).val ↔ s=t := Fin.ext_iff.symm.trans (ord d).apply_eq_iff_eq
      rw [st]
      have eq : ∀ k l : Fin 4,(k.val≠l.val ∧ ¬(k.val=0 ∧ l.val=1)) ↔ inside k l := by
        unfold inside adjacent
        decide +kernel
      exact and_congr_right fun _ => eq k l

def indexedEdge (d : Data) (i j : Fin (side d)) :=
  decide (joined (sourceBoard d.table) (pins d).toFinset ((number d).symm i) ((number d).symm j))

theorem local_bit (d : Data) (a b : Fin (side d)) : oriented d a.val b.val=indexedEdge d a b := by
  obtain ⟨u,rfl⟩ := (number d).surjective a
  obtain ⟨v,rfl⟩ := (number d).surjective b
  apply Bool.eq_iff_iff.mpr
  simp only [indexedEdge,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact oriented_correct _ _ _

theorem raw_bit (d : Data) (u v : Fin (total d)) :
    rawAdj d u.val v.val=crossBit (indexedEdge d) u v := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective v
  unfold crossBit
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i => cases b with
    | inl j =>
      change rawAdj d i.val j.val=_
      simp [rawAdj,i.isLt,j.isLt]
    | inr j =>
      change rawAdj d i.val (side d+j.val)=_
      simp [rawAdj,i.isLt,local_bit]
  | inr i => cases b with
    | inl j =>
      change rawAdj d (side d+i.val) j.val=_
      simp [rawAdj,j.isLt,local_bit]
    | inr j =>
      change rawAdj d (side d+i.val) (side d+j.val)=_
      simp [rawAdj]

end PathExtension.PlanarCube.Writer
