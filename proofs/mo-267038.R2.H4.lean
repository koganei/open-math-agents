import OMAReductions.R_mo_267038_R2
import Mathlib

/-! Each path part chooses a distinct ordered edge of the input. This bounds the full path
transcript and gives the complete NP witness argument independently of the verifier implementation. -/
namespace PathExtension
open OMA.S_mo_267038
noncomputable section

def matrix {n} (G : SimpleGraph (Fin n)) : List Bool := by
  classical exact (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)
def bitLabel {n} (v : Fin n) := (List.finRange n).map fun w => decide (w=v)
def bitPath {n} (a : Fin 4 → Fin n) := (List.finRange 4).flatMap fun i => bitLabel (a i)

theorem dissect {n} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) :
    encode G paths=List.replicate n true++false::(matrix G++paths.flatMap bitPath) := by
  classical
  simp only [encode,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem prefix_free (n m : ℕ) (a b : List Bool)
    (eq : List.replicate n true++false::a=List.replicate m true++false::b) : n=m ∧ a=b := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at eq
    | succ m =>
      obtain ⟨rfl,rfl⟩ := ih m (by simpa [List.replicate_succ] using eq)
      exact ⟨rfl,rfl⟩

theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : ℕ) (size : ∀ x,(f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,size,Nat.succ_mul,Nat.add_comm]

theorem flat_compare {α β : Type} (xs : List α) (f g : α → List β) (size : ∀ x,(f x).length=(g x).length)
    (eq : xs.flatMap f=xs.flatMap g) : ∀ x∈xs,f x=g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.append_inj eq (size a)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact first
    · exact ih tail x hx

theorem matrix_length {n} (G : SimpleGraph (Fin n)) : (matrix G).length=n*n := by
  classical unfold matrix
  rw [flat_length _ _ n (by simp),List.length_finRange]

theorem matrix_inj {n} : Function.Injective (matrix (n := n)) := by
  classical
  intro G H eq
  ext i j
  have rows := flat_compare (List.finRange n) _ _ (by simp) eq i (by simp)
  have same := (List.map_inj_left.mp rows) j (by simp)
  change decide (G.Adj i j)=decide (H.Adj i j) at same
  simpa using same

theorem label_inj {n} : Function.Injective (bitLabel (n := n)) := by
  intro x y eq
  have h := (List.map_inj_left.mp eq) x (by simp)
  simpa using h

theorem path_size {n} (a : Fin 4 → Fin n) : (bitPath a).length=4*n := by
  unfold bitPath
  rw [flat_length _ _ n (by simp [bitLabel]),List.length_finRange]

theorem bitpath_inj {n} : Function.Injective (bitPath (n := n)) := by
  intro a b eq
  funext i
  exact label_inj (flat_compare (List.finRange 4) _ _ (by simp [bitLabel]) eq i (by simp))

theorem flat_inj {α β : Type} (f : α → List β) (hf : Function.Injective f) (k : ℕ)
    (pos : 0<k) (sz : ∀ a,(f a).length=k) : Function.Injective (fun xs : List α => xs.flatMap f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    have lens := congrArg List.length eq
    simp only [List.flatMap_nil,List.length_nil,flat_length ys f k sz] at lens
    have yl : ys.length=0 := by rcases Nat.mul_eq_zero.mp lens.symm with h|h <;> omega
    simpa using (List.length_eq_zero_iff.mp yl).symm
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) eq
    · have lens := congrArg List.length eq
      simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,sz] at lens
      omega
    · obtain ⟨first,tail⟩ := List.append_inj eq ((sz x).trans (sz y).symm)
      rw [hf first,ih tail]

theorem same_code {n} (G H : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n))
    (eq : encode G xs=encode H ys) : G=H ∧ xs=ys := by
  rw [dissect,dissect] at eq
  have payload := (prefix_free n n _ _ eq).2
  obtain ⟨gm,pm⟩ := List.append_inj payload ((matrix_length G).trans (matrix_length H).symm)
  refine ⟨matrix_inj gm,?_⟩
  cases n with
  | zero =>
    have empty (zs : List (Fin 4 → Fin 0)) : zs=[] := by
      cases zs with
      | nil => rfl
      | cons z _ => exact Fin.elim0 (z 0)
    rw [empty xs,empty ys]
  | succ n => exact flat_inj _ bitpath_inj (4*(n+1)) (by omega) path_size pm

theorem recognition_encode {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    Recognition (encode G xs) ↔
      (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧ Extends G xs := by
  constructor
  · rintro ⟨m,H,ys,eq,rest⟩
    have pref := eq
    rw [dissect,dissect] at pref
    obtain ⟨rfl,_⟩ := prefix_free m n _ _ pref
    obtain ⟨rfl,rfl⟩ := same_code H G ys xs eq
    exact rest
  · exact fun h => ⟨n,G,xs,rfl,h⟩
theorem code_length {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    (encode G xs).length=n+1+n*n+xs.length*(4*n) := by
  rw [dissect,List.length_append,List.length_cons,List.length_replicate,List.length_append,matrix_length,flat_length _ _ _ path_size]
  omega


end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

def transcript {n} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :=
  (∀ a∈xs,IsPath G a ∧ pathEdges a∈ys.toFinset.image pathEdges) ∧
  (∀ b∈ys,IsPath G b) ∧
  (∀ e∈G.edgeSet,∃! P,P∈ys.toFinset.image pathEdges ∧ e∈P)

theorem transcript_sound {n} {G : SimpleGraph (Fin n)} {xs ys : List (Fin 4 → Fin n)}
    (h : transcript G xs ys) : Extends G xs := by
  refine ⟨ys.toFinset.image pathEdges,h.1,?_,h.2.2⟩
  intro P mem
  obtain ⟨a,hm,rfl⟩ := mem_image.mp mem
  exact ⟨a,h.2.1 _ (List.mem_toFinset.mp hm),rfl⟩

theorem transcript_exists {n} {G : SimpleGraph (Fin n)} {xs : List (Fin 4 → Fin n)}
    (h : Extends G xs) : ∃ ys,ys.length≤n*n ∧ transcript G xs ys := by
  classical
  obtain ⟨parts,req,path,cover⟩ := h
  let rep (P : parts) := (path P.val P.prop).choose
  have spec (P : parts) : IsPath G (rep P) ∧ P.val=pathEdges (rep P) := (path P.val P.prop).choose_spec
  let ys := (univ : Finset parts).toList.map rep
  have images : ys.toFinset.image pathEdges=parts := by
    ext P
    constructor
    · intro hm
      obtain ⟨a,am,rfl⟩ := mem_image.mp hm
      obtain ⟨T,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp am)
      exact (spec T).2 ▸ T.prop
    · intro Pm
      let t : parts := ⟨P,Pm⟩
      exact mem_image.mpr ⟨rep t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,by simp,rfl⟩),(spec t).2.symm⟩
  let key (P : parts) := (rep P 0,rep P 1)
  have keyed : Function.Injective key := by
    intro P Q eq
    have eP : s(rep P 0,rep P 1)∈G.edgeSet := (spec P).1.2.1
    have contain (T : parts) : s(rep T 0,rep T 1)∈T.val := by rw [(spec T).2]; simp [pathEdges]
    have wires : s(rep P 0,rep P 1)=s(rep Q 0,rep Q 1) := congrArg (fun x : Fin n×Fin n => s(x.1,x.2)) eq
    exact Subtype.ext ((cover _ eP).unique ⟨P.prop,contain P⟩ ⟨Q.prop,wires ▸ contain Q⟩)
  have bound := Fintype.card_le_of_injective _ keyed
  refine ⟨ys,by simpa [ys] using bound,?_⟩
  unfold transcript
  rw [images]
  refine ⟨req,?_,cover⟩
  intro a hm
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hm
  exact (spec T).1

def witness (x w : List Bool) := ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)),
  encode G xs=x ∧ encode G ys=w ∧ (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧ transcript G xs ys

theorem short_witness (x : List Bool) :
    Recognition x ↔ ∃ w, w.length≤(x.length+1)*(4*x.length+1) ∧ witness x w := by
  constructor
  · rintro ⟨n,G,xs,rfl,deg,bridge,h⟩
    obtain ⟨ys,len,cert⟩ := transcript_exists h
    refine ⟨encode G ys,?_,n,G,xs,ys,rfl,rfl,deg,bridge,cert⟩
    let L := (encode G xs).length
    have eq : L=n+1+n*n+xs.length*(4*n) := code_length G xs
    have a : n≤L := by omega
    have b : ys.length≤L := by omega
    have prod := Nat.mul_le_mul b (Nat.mul_le_mul_left 4 a)
    rw [code_length G ys]
    change _≤(L+1)*(4*L+1)
    nlinarith only [prod,(show n+1+n*n≤L by omega)]
  · rintro ⟨w,_,n,G,xs,ys,rfl,_,deg,bridge,cert⟩
    exact ⟨n,G,xs,rfl,deg,bridge,transcript_sound cert⟩
end
end PathExtension


theorem OMA.solution : OMA.R_mo_267038_R2.H4 := PathExtension.short_witness
