import PaperSource
import CanonicalLanguage
namespace PathExtension.PaperBridge
open Computability CanonicalNAE
noncomputable section

def positive (i : ℕ) : Lit := (i,true)
def pack {n : ℕ} (c : Fin n × Fin n × Fin n) : Triple :=
  (positive c.1,positive c.2.1,positive c.2.2)
def count (F : ThreeSATInstance) := F.numVars+3*F.clauses.length
def clause (F : ThreeSATInstance) (j : ℕ) : Triple :=
  (positive (P156.varN F (3*j)),positive (P156.varN F (3*j+1)),positive (P156.varN F (3*j+2)))
def clauses (F : ThreeSATInstance) := (List.range (count F)).map (clause F)

theorem unrank (F : ThreeSATInstance) : clauses F=(P156.toM (P156.toS3 F)).clauses.map pack := by
  have size : (P156.toM (P156.toS3 F)).clauses.length=count F := P156.nc_toM _
  apply List.ext_getElem
  · simp [clauses,size]
  · intro i h₁ h₂
    have hi : i<(P156.toM (P156.toS3 F)).clauses.length := by simpa using h₂
    obtain ⟨a,b,c⟩ := P156.cl_vals F i hi
    simp [clauses,clause,pack,a,b,c]

theorem pos_nae {n : ℕ} (σ : ℕ → Bool) (c : Fin n × Fin n × Fin n) :
    Formula.localNae σ (pack c) ↔ ¬(σ c.1=σ c.2.1 ∧ σ c.2.1=σ c.2.2) := by
  simp [Formula.localNae,pack,positive,Formula.truth,Clause.nae]
  tauto

theorem unbounded_assignment (Φ : P156.Inst) :
    Φ.Feasible ↔ satisfiable (Φ.clauses.map pack) := by
  constructor
  · rintro ⟨τ,h⟩
    let σ (n : ℕ) := if hv : n<Φ.numVars then τ ⟨n,hv⟩ else false
    refine ⟨σ,?_⟩
    intro t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    apply (pos_nae _ _).mpr
    simpa [σ] using h c hc
  · rintro ⟨σ,h⟩
    refine ⟨fun v => σ v.val,?_⟩
    intro c hc
    exact (pos_nae σ c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

def write (F : ThreeSATInstance) := encode (clauses F)

theorem write_correct (F : ThreeSATInstance) : F ∈ threeSATLanguage ↔ language (write F) := by
  rw [write,language_encode,unrank,←unbounded_assignment,P156.toM_iff,←P156.toS3_sat,mem_threeSATLanguage_iff]

theorem emit_pos {α Γ : Type} [Finite Γ] {ea : α → List Γ} {v : α → ℕ}
    (cv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => litBits (positive (v x))) := by
  have bits := PaperLib.Computability.polyTime_list_replicate cv (P156.qconst true)
  exact (PaperLib.Computability.polyTime_list_append (P156.qconst [true])
    (PaperLib.Computability.polyTime_list_append bits (P156.qconst [false]))).of_eq (fun _ => rfl)

theorem emit_clause :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × ℕ => body (clause p.1 p.2)) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have F : ComputableInPolyTime enc encodeThreeSAT Prod.fst := P156.qfst
  have j : ComputableInPolyTime enc unaryUnit Prod.snd := P156.qsnd
  have a := P156.qmul (P156.qconst 3) j
  have h₀ := emit_pos (P156.cvarN F a)
  have h₁ := emit_pos (P156.cvarN F (P156.qadd a (P156.qconst 1)))
  have h₂ := emit_pos (P156.cvarN F (P156.qadd a (P156.qconst 2)))
  apply (PaperLib.Computability.polyTime_list_append h₀
    (PaperLib.Computability.polyTime_list_append h₁ h₂)).of_eq
  intro p
  simp [clause,body,lits]

theorem writer : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) write := by
  have F := computableInPolyTime_id encodeThreeSAT
  have bound : ComputableInPolyTime encodeThreeSAT unaryUnit count :=
    P156.qadd (P156.cnv F) (P156.qmul (P156.qconst 3) (P156.cnm F))
  apply (bound.build_flatMap_bool emit_clause).of_eq
  intro x
  simp [write,clauses,encode,List.flatMap_map]

theorem canonical_hard : OMA.S_mo_267038.NPHard language :=
  P156.npHard_of_threeSAT ⟨write,writer,write_correct⟩

end
end PathExtension.PaperBridge
#print axioms PathExtension.PaperBridge.canonical_hard

