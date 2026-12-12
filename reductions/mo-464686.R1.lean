import OMAStatements.S_mo_464686

/-! The fixed-order source chooses a subsequence of its given transpositions.
The target instead uses every occurrence in an arbitrary order. Two copies of
the source allow the six-swap cleanup blocks to act independently. Each original
yes or no input maps to a well-formed target. The remaining machine obligations
use the finite-alphabet polynomial-time model of the registered question.
Source: https://mathoverflow.net/questions/464686
Credit: @flash631 for the layered construction and cut argument; @koganei for
the paired construction, raw compiler, and full correctness proof.
-/
namespace OMA.R_mo_464686_R1
open OMA.S_mo_464686

/-- A polynomial-time verifier with polynomially bounded witnesses. -/
def H1 : Prop := InNP swapLanguage

/-- Hardness of the fixed-order optional-switch problem (WPPSG2). -/
def H2 : Prop := ∀ A : Language, InNP A → ∃ g : Word → Word, PolyTime id id g ∧
  ∀ x, ∃ t ps, g x=encodeInstance t ps ∧ WellFormed t ps ∧ (∀ p ∈ ps, p.1≠p.2) ∧
    (A x ↔ ∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t)

/-- A polynomial-time binary writer, including a polynomial clock after precomposition. -/
def H3 : Prop :=
  let written (t : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
    let n := t.length
    let m := ps.length
    let w := n+n
    let k := m+m
    let gates := ps ++ ps.map (fun p => (n+p.1,n+p.2))
    let pin (i : ℕ) := gates[i]?.getD (0,0)
    let pos (i j : ℕ) := w*i+j
    let port (i b : ℕ) := pos (k+1) 0+2*i+b
    let old := (List.range k).flatMap fun i =>
      (List.range w).map fun j => if j=(pin i).1 then port i 0 else if j=(pin i).2 then port i 1 else pos (i+1) j
    let last := t ++ t.map (n+·)
    let parked := (List.range k).flatMap fun i => [pos (i+1) (pin i).1,pos (i+1) (pin i).2]
    let layers := (List.range k).flatMap fun i =>
      ((List.range w).map fun j => (pos i j,pos (i+1) j)) ++
      [(pos i (pin i).1,pos i (pin i).2),(pos i (pin i).1,port i 0),(pos i (pin i).2,port i 1)]
    let cleanup := (List.range m).flatMap fun i =>
      let x := port i 0
      let c := (x,port (m+i) 0)
      let b := (x,port i 1)
      let d := (x,port (m+i) 1)
      [c,c,b,b,d,d]
    (old ++ last ++ parked,layers ++ cleanup)
  ∃ f : Word → Word, (∀ g : Word → Word, PolyTime id id g → PolyTime id id (f ∘ g)) ∧
    ∀ t ps, WellFormed t ps → (∀ p ∈ ps, p.1≠p.2) →
      f (encodeInstance t ps) = encodeInstance (written t ps).1 (written t ps).2

/-- Every fixed-order optional instance is equivalent to its compulsory-swap output. -/
def H4 : Prop :=
  let written (t : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
    let n := t.length
    let m := ps.length
    let w := n+n
    let k := m+m
    let gates := ps ++ ps.map (fun p => (n+p.1,n+p.2))
    let pin (i : ℕ) := gates[i]?.getD (0,0)
    let pos (i j : ℕ) := w*i+j
    let port (i b : ℕ) := pos (k+1) 0+2*i+b
    let old := (List.range k).flatMap fun i =>
      (List.range w).map fun j => if j=(pin i).1 then port i 0 else if j=(pin i).2 then port i 1 else pos (i+1) j
    let last := t ++ t.map (n+·)
    let parked := (List.range k).flatMap fun i => [pos (i+1) (pin i).1,pos (i+1) (pin i).2]
    let layers := (List.range k).flatMap fun i =>
      ((List.range w).map fun j => (pos i j,pos (i+1) j)) ++
      [(pos i (pin i).1,pos i (pin i).2),(pos i (pin i).1,port i 0),(pos i (pin i).2,port i 1)]
    let cleanup := (List.range m).flatMap fun i =>
      let x := port i 0
      let c := (x,port (m+i) 0)
      let b := (x,port i 1)
      let d := (x,port (m+i) 1)
      [c,c,b,b,d,d]
    (old ++ last ++ parked,layers ++ cleanup)
  ∀ t ps, WellFormed t ps → (∀ p ∈ ps, p.1≠p.2) →
    ((∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t) ↔
      swapLanguage (encodeInstance (written t ps).1 (written t ps).2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_464686.main := by
  rintro mem hard ⟨f,cost,emits⟩ correct
  refine ⟨mem,?_⟩
  intro A ha
  obtain ⟨g,fast,src⟩ := hard A ha
  refine ⟨f ∘ g,cost g fast,?_⟩
  intro x
  obtain ⟨t,ps,word,valid,ne,reach⟩ := src x
  change A x ↔ swapLanguage (f (g x))
  rw [word,emits t ps valid ne]
  exact reach.trans (correct t ps valid ne)

end OMA.R_mo_464686_R1
