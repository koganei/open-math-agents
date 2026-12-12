import OMAStatements.S_mo_267038

/-! Split the exact TM2-language question into a verifier implementation, a hardness reduction
to colored triples, the graph equivalence, and the short witness bound. H3 and H4 have accompanying
proofs. Fiala proved hardness of cubic bipartite edge precoloring extension. @grp06 supplied the
prior two-block mathematical construction. The H3 file also verifies a single-block gadget.
Source: https://mathoverflow.net/questions/267038
Credit: @koganei; original statement by @leyanpan; earlier membership/hardness split by @theopavlove. -/
namespace OMA.R_mo_267038_R2
open OMA.S_mo_267038

/-- A polynomial-time machine implementing the given transcript check. -/
def H1 : Prop := ∃ v : List Bool × List Bool → Bool, PolyTime encodePair (fun b => [b]) v ∧
  ∀ x w : List Bool, v (x,w)=true ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)),
    encode G xs=x ∧ encode G ys=w ∧ (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧
    (∀ a∈xs, IsPath G a ∧ pathEdges a∈ys.toFinset.image pathEdges) ∧ (∀ b∈ys,IsPath G b) ∧
    (∀ e∈G.edgeSet,∃! P,P∈ys.toFinset.image pathEdges ∧ e∈P)

/-- Machine-level hardness of producing well-formed bipartite instances with colored triples. -/
def H2 : Prop := ∀ A : List Bool → Prop, InNP A → ∃ f : List Bool → List Bool, PolyTime id id f ∧
  ∀ x : List Bool, ∃ (n : ℕ) (E : Finset (Fin n × Fin n)) (xs : List ((Fin n × Fin n) × (Fin n × Fin n))), (∀ v : Fin n,(E.filter (fun e => e.1=v)).card=3 ∧ (E.filter (fun e => e.2=v)).card=3) ∧
    let G := SimpleGraph.fromRel (fun x y : Fin (n+n) => ∃ e∈E, x=Fin.castAdd n e.1 ∧ y=Fin.natAdd n e.2)
    let paths := xs.map (fun q => ![Fin.natAdd n q.2.2,Fin.castAdd n q.1.1,Fin.natAdd n q.1.2,Fin.castAdd n q.2.1])
    f x=encode G paths ∧ (A x ↔ ∃ c : Fin n × Fin n → Fin 3,
      (∀ i k,∃! j,(i,j)∈E ∧ c (i,j)=k) ∧ (∀ j k,∃! i,(i,j)∈E ∧ c (i,j)=k) ∧
      ∀ q∈xs,q.1.1≠q.2.1 ∧ q.1.2≠q.2.2 ∧ ∀ k : Fin 3,
        let z := ![q.1,(q.1.1,q.2.2),(q.2.1,q.1.2)] k
        z∈E ∧ c z=k)

/-- The exact registered language recognizes the colored triples on cubic bipartite graphs. -/
def H3 : Prop := ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (xs : List ((Fin n × Fin n) × (Fin n × Fin n))), (∀ v : Fin n,(E.filter (fun e => e.1=v)).card=3 ∧ (E.filter (fun e => e.2=v)).card=3) →
    let G := SimpleGraph.fromRel (fun x y : Fin (n+n) => ∃ e∈E, x=Fin.castAdd n e.1 ∧ y=Fin.natAdd n e.2)
    let paths := xs.map (fun q => ![Fin.natAdd n q.2.2,Fin.castAdd n q.1.1,Fin.natAdd n q.1.2,Fin.castAdd n q.2.1])
    Recognition (encode G paths) ↔ ∃ c : Fin n × Fin n → Fin 3,
      (∀ i k,∃! j,(i,j)∈E ∧ c (i,j)=k) ∧ (∀ j k,∃! i,(i,j)∈E ∧ c (i,j)=k) ∧
      ∀ q∈xs,q.1.1≠q.2.1 ∧ q.1.2≠q.2.2 ∧ ∀ k : Fin 3,
        let z := ![q.1,(q.1.1,q.2.2),(q.2.1,q.1.2)] k
        z∈E ∧ c z=k

/-- The transcript semantics is exact, with a quadratic witness-length bound. -/
def H4 : Prop := ∀ x : List Bool, Recognition x ↔ ∃ w : List Bool,w.length≤(x.length+1)*(4*x.length+1) ∧ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)),
    encode G xs=x ∧ encode G ys=w ∧ (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧
    (∀ a∈xs, IsPath G a ∧ pathEdges a∈ys.toFinset.image pathEdges) ∧ (∀ b∈ys,IsPath G b) ∧
    (∀ e∈G.edgeSet,∃! P,P∈ys.toFinset.image pathEdges ∧ e∈P)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_267038.main := by
  rintro ⟨v,poly,ver⟩ hard semantic witness
  constructor
  · refine ⟨(Polynomial.X+1)*(4*Polynomial.X+1),v,poly,?_⟩
    intro x
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      Polynomial.eval_ofNat,ver] using witness x
  · intro A hp
    obtain ⟨f,fp,output⟩ := hard A hp
    refine ⟨f,fp,?_⟩
    intro x
    obtain ⟨n,E,xs,cub,code,meaning⟩ := output x
    rw [code]
    exact meaning.trans (semantic n E xs cub).symm
end OMA.R_mo_267038_R2
