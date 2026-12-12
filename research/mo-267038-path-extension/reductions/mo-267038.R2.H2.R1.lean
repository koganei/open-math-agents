import OMAReductions.R_mo_267038_R2

/-! Split path-extension hardness at an explicit signed NAE-3-SAT language.
The first step derives its hardness from Cook–Levin and 3-SAT. The second
constructs the cubic bipartite graph and the prescribed paths on every input.
It includes the polynomial-time bound after precomposition, for precisely the
machine convention in the original question.
Source: https://mathoverflow.net/questions/267038
Credit: @koganei; @jonradoff and Google DeepMind's PaperLib supply the source hardness library.
-/
namespace OMA.R_mo_267038_R2_H2_R1
open OMA.S_mo_267038

/-- Signed NAE-3-SAT with a sign bit, unary variable index and zero terminator per literal. -/
def H1 : Prop :=
  let lit := ℕ × Bool
  let bits (p : lit) := p.2 :: (List.replicate p.1 true ++ [false])
  let val (σ : ℕ → Bool) (p : lit) := if p.2 then σ p.1 else !(σ p.1)
  let S (w : List Bool) := ∃ ts : List (lit × lit × lit),
    (ts.flatMap (fun t => [t.1,t.2.1,t.2.2].flatMap bits))=w ∧
    ∃ σ : ℕ → Bool,∀ t∈ts,(!((val σ t.1==val σ t.2.1) && (val σ t.2.1==val σ t.2.2)))=true
  NPHard S

/-- A total, polynomial graph writer for the same language on all binary input words. -/
def H2 : Prop :=
  let lit := ℕ × Bool
  let bits (p : lit) := p.2 :: (List.replicate p.1 true ++ [false])
  let val (σ : ℕ → Bool) (p : lit) := if p.2 then σ p.1 else !(σ p.1)
  let S (w : List Bool) := ∃ ts : List (lit × lit × lit),
    (ts.flatMap (fun t => [t.1,t.2.1,t.2.2].flatMap bits))=w ∧
    ∃ σ : ℕ → Bool,∀ t∈ts,(!((val σ t.1==val σ t.2.1) && (val σ t.2.1==val σ t.2.2)))=true
  ∃ g : List Bool → List Bool, (∀ f : List Bool → List Bool, PolyTime id id f → PolyTime id id (g ∘ f)) ∧
  ∀ x : List Bool, ∃ (n : ℕ) (E : Finset (Fin n × Fin n)) (xs : List ((Fin n × Fin n) × (Fin n × Fin n))), (∀ v : Fin n,(E.filter (fun e => e.1=v)).card=3 ∧ (E.filter (fun e => e.2=v)).card=3) ∧
    let G := SimpleGraph.fromRel (fun x y : Fin (n+n) => ∃ e∈E, x=Fin.castAdd n e.1 ∧ y=Fin.natAdd n e.2)
    let paths := xs.map (fun q => ![Fin.natAdd n q.2.2,Fin.castAdd n q.1.1,Fin.natAdd n q.1.2,Fin.castAdd n q.2.1])
    g x=encode G paths ∧ (S x ↔ ∃ c : Fin n × Fin n → Fin 3,
      (∀ i k,∃! j,(i,j)∈E ∧ c (i,j)=k) ∧ (∀ j k,∃! i,(i,j)∈E ∧ c (i,j)=k) ∧
      ∀ q∈xs,q.1.1≠q.2.1 ∧ q.1.2≠q.2.2 ∧ ∀ k : Fin 3,
        let z := ![q.1,(q.1.1,q.2.2),(q.2.1,q.1.2)] k
        z∈E ∧ c z=k)

theorem main : H1 → H2 → OMA.R_mo_267038_R2.H2 := by
  intro src graph A hA
  obtain ⟨f,cost,correct⟩ := src A hA
  obtain ⟨g,compile,meaning⟩ := graph
  refine ⟨g ∘ f,compile f cost,?_⟩
  intro x
  obtain ⟨n,E,qs,reg,word,answer⟩ := meaning (f x)
  exact ⟨n,E,qs,reg,word,(correct x).trans answer⟩

end OMA.R_mo_267038_R2_H2_R1
