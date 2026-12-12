import OMAReductions.R_mo_464686_R1
import Mathlib

/-! Fixed-order optional swaps via precoloring extension on cubic bipartite graphs.
Cook–Levin supplies the NP-hard source. Fiala supplied the precoloring gadgets.
The last step represents left, right and color classes by optional switches.
Credit: @jonradoff, Google DeepMind PaperLib, @koganei.
-/
namespace OMA.R_mo_464686_R1_H2_R1
open OMA.S_mo_464686

/-- Every NP language reduces to signed NAE-3-SAT. -/
def H1 : Prop :=
  let lit := ℕ × Bool
  let bits (p : lit) := p.2 :: (List.replicate p.1 true ++ [false])
  let val (a : ℕ → Bool) (p : lit) := if p.2 then a p.1 else !(a p.1)
  let S (w : Word) := ∃ ts : List (lit × lit × lit),
    (ts.flatMap (fun t => [t.1,t.2.1,t.2.2].flatMap bits))=w ∧
    ∃ a : ℕ → Bool,∀ t∈ts,(!((val a t.1==val a t.2.1) && (val a t.2.1==val a t.2.2)))=true
  ∀ A : Language, InNP A → ∃ f : Word → Word, PolyTime id id f ∧ ∀ x, A x ↔ S (f x)

/-- A total compiler to cubic precolored tables, including all source no instances. -/
def H2 : Prop :=
  let lit := ℕ × Bool
  let bits (p : lit) := p.2 :: (List.replicate p.1 true ++ [false])
  let val (a : ℕ → Bool) (p : lit) := if p.2 then a p.1 else !(a p.1)
  let S (w : Word) := ∃ ts : List (lit × lit × lit),
    (ts.flatMap (fun t => [t.1,t.2.1,t.2.2].flatMap bits))=w ∧
    ∃ a : ℕ → Bool,∀ t∈ts,(!((val a t.1==val a t.2.1) && (val a t.2.1==val a t.2.2)))=true
  let cell := Option (Option (Fin 3))
  let digit : cell → Word
    | none => [false,false,false]
    | some none => [true,false,false]
    | some (some k) => [true,decide (k≠0),decide (k≠1)]
  let word (n : ℕ) (T : Fin n → Fin n → cell) := List.replicate n true ++
    false::((List.finRange (n*n)).flatMap fun p =>
      let e : Fin n × Fin n := finProdFinEquiv.symm p
      digit (T e.1 e.2))
  let cubic (n : ℕ) (T : Fin n → Fin n → cell) :=
    (∀ a, (Finset.univ.filter (fun b => (T a b).isSome)).card=3) ∧
    ∀ b, (Finset.univ.filter (fun a => (T a b).isSome)).card=3
  let fits {n : ℕ} (r : Fin n → cell) (c : Fin n → Fin 3) :=
    (∀ i j, (r i).isSome → (r j).isSome → c i=c j → i=j) ∧
    ∀ i k, r i=some (some k) → c i=k
  let possible (n : ℕ) (T : Fin n → Fin n → cell) := ∃ c : Fin n → Fin n → Fin 3,
    (∀ a, fits (T a) (c a)) ∧ ∀ b, fits (fun a => T a b) (fun a => c a b)
  ∃ f : Word → Word, (∀ g : Word → Word, PolyTime id id g → PolyTime id id (f ∘ g)) ∧
    ∀ x : Word, ∃ (n : ℕ) (T : Fin n → Fin n → cell), f x=word n T ∧ cubic n T ∧ (S x ↔ possible n T)

/-- Local optional swaps route exactly the extendible edge precolorings. -/
def H3 : Prop :=
  let cell := Option (Option (Fin 3))
  let digit : cell → Word
    | none => [false,false,false]
    | some none => [true,false,false]
    | some (some k) => [true,decide (k≠0),decide (k≠1)]
  let word (n : ℕ) (T : Fin n → Fin n → cell) := List.replicate n true ++
    false::((List.finRange (n*n)).flatMap fun p =>
      let e : Fin n × Fin n := finProdFinEquiv.symm p
      digit (T e.1 e.2))
  let cubic (n : ℕ) (T : Fin n → Fin n → cell) :=
    (∀ a, (Finset.univ.filter (fun b => (T a b).isSome)).card=3) ∧
    ∀ b, (Finset.univ.filter (fun a => (T a b).isSome)).card=3
  let fits {n : ℕ} (r : Fin n → cell) (c : Fin n → Fin 3) :=
    (∀ i j, (r i).isSome → (r j).isSome → c i=c j → i=j) ∧
    ∀ i k, r i=some (some k) → c i=k
  let possible (n : ℕ) (T : Fin n → Fin n → cell) := ∃ c : Fin n → Fin n → Fin 3,
    (∀ a, fits (T a) (c a)) ∧ ∀ b, fits (fun a => T a b) (fun a => c a b)
  ∃ f : Word → Word, (∀ g : Word → Word, PolyTime id id g → PolyTime id id (f ∘ g)) ∧
    ∀ (n : ℕ) (T : Fin n → Fin n → cell), cubic n T →
      ∃ t ps, f (word n T)=encodeInstance t ps ∧ WellFormed t ps ∧ (∀ p∈ps,p.1≠p.2) ∧
      (possible n T ↔ ∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t)

theorem main : H1 → H2 → H3 → OMA.R_mo_464686_R1.H2 := by
  rintro source ⟨g,cg,hg⟩ ⟨h,ch,hh⟩ A np
  obtain ⟨f,cf,correct⟩ := source A np
  refine ⟨h ∘ (g ∘ f),ch _ (cg _ cf),?_⟩
  intro x
  obtain ⟨n,T,word,cubic,table⟩ := hg (f x)
  obtain ⟨t,ps,output,valid,distinct,answer⟩ := hh n T cubic
  exact ⟨t,ps,by simpa only [Function.comp_apply,word] using output,valid,distinct,(correct x).trans (table.trans answer)⟩

end OMA.R_mo_464686_R1_H2_R1
