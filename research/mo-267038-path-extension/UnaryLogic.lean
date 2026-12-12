import UnaryOps
namespace PathExtension.UnaryOps
open Turing CLRS.Chapter34.Turing.PolyBuilder
open WordOps BoundedRows
open ThreeCNF.SharedNAE (uniform thenWord)

noncomputable def existsN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Test e (fun d => (List.finRange (b d)).any fun i => p ⟨d,i⟩) := by
  let checks := loop B P
  refine uniform (thenWord checks (statefulFlatMap_computableInPolyTime anySpec)) (fun d => ?_)
  change rewriteStatefulFlatMapFrom anySpec false (collect b (fun q => [p q]) d)=_
  rw [any_run]
  simp [collect]

noncomputable def lt {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d<g d)) := by
  let test := eqNat (counter e g) (lift g F)
  refine uniform (existsN G test) (fun d => ?_)
  apply congrArg List.singleton
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨i,eq⟩; exact eq ▸ i.isLt
  · intro h; exact ⟨⟨f d,h⟩,rfl⟩

noncomputable def le {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d≤g d)) := by
  refine uniform (notTest (lt G F)) (fun d => ?_)
  change [!decide (g d<f d)]=[decide (f d≤g d)]
  by_cases h : f d≤g d <;> simp_all

noncomputable def count {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Unary e (fun d => (List.finRange (b d)).countP fun i => p ⟨d,i⟩) := by
  let emit := guarded P (constant (BoundedRows.inner e b) [()])
  refine fromLength (loop B emit) (fun d => ?_)
  change ((List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then [()] else [])).length=_
  generalize List.finRange (b d)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p ⟨d,x⟩=true <;> simp [List.flatMap_cons,h,ih]

theorem select_only {A Y : Type} [DecidableEq A] (xs : List A) (x : A) (v : A → List Y)
    (nd : xs.Nodup) (mem : x∈xs) : xs.flatMap (fun i => if i=x then v i else [])=v x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    by_cases h : y=x
    · subst y
      have tail : ys.flatMap (fun i => if i=x then v i else [])=[] :=
        List.flatMap_eq_nil_iff.mpr fun z hz => by
          have ne : z≠x := fun e => fresh (e ▸ hz)
          simp only [if_neg ne]
      simp [List.flatMap_cons,tail]
    · have later := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simp [List.flatMap_cons,h,ih unique later]

/-- Recover a uniquely specified, bounded unary value. The body may test the
candidate against the original input with any verified polynomial-time machine. -/
noncomputable def findNat {D X : Type} [Fintype X] {e : D → List X} {b f : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) (small : ∀ d,f d<b d)
    (spec : ∀ q : Ix b,p q=true ↔ q.2.val=f q.1) : Unary e f := by
  let emit := guarded P (raw (counter e b))
  refine typed (uniform (loop B emit) (fun d => ?_))
  let k : Fin (b d) := ⟨f d,small d⟩
  have eq (i : Fin (b d)) : p ⟨d,i⟩=true ↔ i=k := (spec ⟨d,i⟩).trans (show i.val=k.val ↔ i=k from Fin.ext_iff.symm)
  change (List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then ticks i.val else [])=ticks (f d)
  simp only [eq]
  exact select_only _ k (fun i => ticks i.val) (List.nodup_finRange _) (List.mem_finRange _)

noncomputable def succ {D X : Type} [Fintype X] {e : D → List X} {f : D → ℕ} (F : Unary e f) :
    Unary e (fun d => f d+1) := add F (constNat e 1)

noncomputable def branch {D X : Type} [Fintype X] {e : D → List X} {p : D → Bool} {f g : D → ℕ}
    (P : Test e p) (F : Unary e f) (G : Unary e g) : Unary e (fun d => if p d then f d else g d) := by
  refine typed (uniform (append (guarded P (raw F)) (guarded (notTest P) (raw G))) (fun d => ?_))
  cases p d <;> simp

end PathExtension.UnaryOps

