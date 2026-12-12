import BoardAccess
namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps UnaryOps

def pins (d : Data) := marks d.table
def ord (d : Data) := markIndex (pins d) (marks_nodup d.table)
def number (d : Data) := coordinates (pins d) (marks_nodup d.table)
def side (d : Data) := d.n+(pins d).length*3
def numPaths (d : Data) := (pins d).length
def total (d : Data) := side d+side d
def picked (d : Data) (k : ℕ) := RankSelect.nth (marked d) (d.n*d.n) k

theorem mark_numbers (d : Data) : (pins d).map (fun e => (finProdFinEquiv e).val)=
    RankSelect.indices (marked d) (d.n*d.n) := by
  have aux (js : List (Fin (d.n*d.n))) :
      ((js.map (edgeAt d)).filter (fun e => (d.table e).join.isSome)).map (fun e => (finProdFinEquiv e).val)=
      (js.map Fin.val).filter (marked d) := by
    induction js with
    | nil => rfl
    | cons i js ih =>
      have ev : finProdFinEquiv (edgeAt d i)=i := Equiv.apply_symm_apply _ _
      have eq := (facts d i).2.1
      cases h : marked d i <;> simp only [List.map_cons,List.filter_cons,←eq,h,Bool.false_eq_true,if_false,if_true,ev,ih]
  have vals : (List.finRange (d.n*d.n)).map Fin.val=List.range (d.n*d.n) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [RankSelect.indices,←vals]
  exact aux _

theorem paths_count (d : Data) : RankSelect.count (marked d) (d.n*d.n)=numPaths d := by
  simpa only [RankSelect.count,numPaths,List.length_map] using (congrArg List.length (mark_numbers d)).symm

theorem picked_at (d : Data) (i : Fin (pins d).length) :
    picked d i.val=(finProdFinEquiv ((pins d).get i)).val := by
  rw [picked,RankSelect.nth,←mark_numbers,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem edge_picked (d : Data) (s : ↥(pins d).toFinset) :
    picked d (ord d s).val=(finProdFinEquiv s.val).val := by
  rw [picked_at]
  have eq := (ord d).symm_apply_apply s
  exact congrArg (fun v : ↥(pins d).toFinset => (finProdFinEquiv v.val).val) eq

noncomputable def pathCountAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => numPaths (s c)) := by
  let b := mul (dimAt S) (dimAt S)
  let M := RankSelect.prefixCount mask S b
  have eq : (fun c => RankSelect.count (marked (s c)) ((s c).n*(s c).n))=(fun c => numPaths (s c)) :=
    funext fun c => paths_count (s c)
  exact eq ▸ M

noncomputable def sideAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => side (s c)) :=
  add (dimAt S) (mul (pathCountAt S) (constNat e 3))

noncomputable def totalAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => total (s c)) :=
  add (sideAt S) (sideAt S)

noncomputable def pickedAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (K : Unary e k) : Unary e (fun c => picked (s c) (k c)) :=
  RankSelect.selectMachine mask S (mul (dimAt S) (dimAt S)) K

theorem core_number (d : Data) (i : Fin d.n) : (number d (.inl i)).val=i.val := rfl
theorem pin_number (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    (number d (.inr (s,k))).val=d.n+(k.val+3*(ord d s).val) := rfl

def position (d : Data) (u : ℕ) := (u-d.n)/3
def port (d : Data) (u : ℕ) := (u-d.n)%3
def endpoint (d : Data) (u : ℕ) := picked d (position d u)

theorem pin_position (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    position d (number d (.inr (s,k))).val=(ord d s).val := by
  rw [position,pin_number]; omega

theorem pin_port (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    port d (number d (.inr (s,k))).val=k.val := by
  rw [port,pin_number]; omega

theorem pin_endpoints (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    endpoint d (number d (.inr (s,k))).val / d.n=s.val.1.val ∧
    endpoint d (number d (.inr (s,k))).val % d.n=s.val.2.val := by
  rw [endpoint,pin_position,edge_picked]
  have h := finProdFinEquiv.symm_apply_apply s.val
  exact ⟨congrArg (fun p : Edge d.n => p.1.val) h,congrArg (fun p : Edge d.n => p.2.val) h⟩

end PathExtension.BoardAccess

