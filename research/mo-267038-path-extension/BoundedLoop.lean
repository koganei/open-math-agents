import BoundedRows
namespace PathExtension.BoundedRows
open Turing CLRS.Chapter34.Turing.PolyBuilder
open ThreeCNF.SharedNAE (uniform thenWord substitute)
open WordOps PointQuery

theorem sum_len {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (combined e b d).length=(e d).length+b d := by simp [combined,extend]

def segment {D X : Type} (e : D → List X) (d : D) (j : ℕ) :=
  if j<(e d).length then [] else chunk (extend e d (j-(e d).length))

theorem before_eq {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) :
    before e b p=segment e p.1 p.2.val := by
  obtain ⟨d,j⟩ := p
  have size : j.val < (e d).length+b d := j.isLt.trans_le (sum_len e b d).le
  by_cases h : j.val<(e d).length
  · have ht : isTick ((combined e b d).get j)=false := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=false
      rw [List.getElem_append_left (by simpa using h),List.getElem_map]; rfl
    simp only [before,ht,Bool.false_eq_true,if_false,segment,if_pos h]
  · have ht : isTick ((combined e b d).get j)=true := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=true
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),List.getElem_replicate]; rfl
    simp only [before,ht,if_true,segment,if_neg h]
    let k := j.val-(e d).length
    have eq : j.val=(e d).length+k := by dsimp [k]; omega
    change rewriteStatefulFlatMap (takeSpec X) (Focus.point (extend e d (b d)) j.val)=chunk (extend e d k)
    conv_lhs => rw [eq]
    exact take_index e d _ _ (by dsimp [k]; omega)

theorem flat_indices {Y : Type} (n : ℕ) (f : ℕ → List Y) :
    (List.finRange n).flatMap (fun i => f i.val)=(List.range n).flatMap f := by
  have h : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← h,List.flatMap_map]

theorem prefix_skip {D X : Type} (e : D → List X) (d : D) (n : ℕ) :
    (List.range ((e d).length+n)).flatMap (segment e d)=(List.range n).flatMap (fun i => chunk (extend e d i)) := by
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  have skip : (List.range (e d).length).flatMap (segment e d)=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj; simp [segment,List.mem_range.mp hj]
  rw [skip,List.nil_append]
  congr 1
  funext j
  simp [segment]

theorem index_records {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (positions (combined e b) d).flatMap (before e b)=Records.framed (inner e b) (indices b d) := by
  have first : (positions (combined e b) d).flatMap (before e b)=
      (List.finRange (combined e b d).length).flatMap (fun j => segment e d j.val) := by
    rw [positions,List.flatMap_map]
    congr 1
    funext j; exact before_eq e b ⟨d,j⟩
  have last : Records.framed (inner e b) (indices b d)=
      (List.finRange (b d)).flatMap (fun j => chunk (extend e d j.val)) := by
    simp only [Records.framed,Records.pack,indices,List.map_map,List.flatMap_map]
    rfl
  rw [first,last,flat_indices _ (segment e d),flat_indices _ (fun j => chunk (extend e d j)),sum_len,prefix_skip]

/-- Produce one terminated context record with its unary index for every i < b(d).
The simulation of the body therefore only needs a specification on valid indices. -/
noncomputable def indexMachine {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} (B : Unary e b) :
    TM2ComputableInPolyTime e (Records.framed (inner e b)) (indices b) := by
  let encoding := combinedMachine B
  let typed : TM2ComputableInPolyTime e (combined e b) id := {encoding with outputsFun := encoding.outputsFun}
  let scan := each (beforeMachine e b)
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch typed scan)
  refine {both with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,index_records] using both.outputsFun d

def collect {D : Type} {Y : Type} (b : D → ℕ) (body : Ix b → List Y) (d : D) :=
  (List.finRange (b d)).flatMap fun i => body ⟨d,i⟩

noncomputable def loop {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {b : D → ℕ}
    {f : Ix b → List Y} (B : Unary e b) (M : TM2ComputableInPolyTime (inner e b) id f) :
    TM2ComputableInPolyTime e id (collect b f) := by
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch (indexMachine B) (batch M))
  refine uniform both (fun d => ?_)
  change ((List.finRange (b d)).map _).flatMap f=_
  rw [List.flatMap_map]; rfl

end PathExtension.BoundedRows

