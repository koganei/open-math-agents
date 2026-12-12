import CubeBijection
namespace PathExtension.PlanarCube.Counting
open Finset SimpleGraph OMA.S_mo_267038
noncomputable section

/-- The actual set-valued witness in the definition of the registered language. -/
def Partitions {m} (G : SimpleGraph (Fin m)) (xs : List (Fin 4 → Fin m)) :=
  {parts : Finset (Finset (Sym2 (Fin m))) //
    (∀ a∈xs,IsPath G a ∧ pathEdges a∈parts) ∧
    (∀ P∈parts,∃ a,IsPath G a ∧ P=pathEdges a) ∧
    (∀ e∈G.edgeSet,∃! P,P∈parts ∧ e∈P)}

def readParts {n m} (d : Labels n m) {G : Board n} {xs : List (Tile n)}
    (p : Partitions (graph d G) (xs.map (vertices d))) : Parts G xs := by
  classical
  let parts := p.val
  have req := p.prop.1
  have paths := p.prop.2.1
  have cover := p.prop.2.2
  let B := (univ : Finset (Tile n)).filter (fun t => valid G t ∧ wires d t∈parts)
  refine ⟨B,⟨fun t ht => (mem_filter.mp ht).2.1,?_⟩,?_⟩
  · intro e he
    obtain ⟨P,⟨Pin,inP⟩,unique⟩ := cover (wire d e) ((wire_mem_edges d e).mpr he)
    obtain ⟨a,ha,Peq⟩ := paths P Pin
    obtain ⟨t,vt,tP⟩ := normalize_path d a ha
    have full := Peq.trans tP
    refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,full ▸ Pin⟩,(mem_wires d t e).mp (full ▸ inP)⟩,?_⟩
    rintro s ⟨sm,contains⟩
    have sc := (mem_filter.mp sm).2
    exact wires_inj d sc.1 vt ((unique _ ⟨sc.2,(mem_wires d s e).mpr contains⟩).trans full)
  · intro t ht
    have spec := req _ (List.mem_map.mpr ⟨t,List.mem_toFinset.mp ht,rfl⟩)
    exact mem_filter.mpr ⟨mem_univ _,valid_of_path d spec.1,path_wires d t ▸ spec.2⟩

def writeParts {n m} (d : Labels n m) {G : Board n} {xs : List (Tile n)}
    (B : Parts G xs) : Partitions (graph d G) (xs.map (vertices d)) := by
  classical
  have h := B.prop.1
  have sub := B.prop.2
  refine ⟨B.val.image (wires d),?_,?_,?_⟩
  · intro a ha
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp ha
    have ht := sub (List.mem_toFinset.mpr mem)
    exact ⟨path_valid d (h.1 _ ht),path_wires d t ▸ mem_image_of_mem _ ht⟩
  · intro P hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact ⟨vertices d t,path_valid d (h.1 _ ht),(path_wires d t).symm⟩
  · intro e he
    obtain ⟨f,fg,rfl⟩ := edge_wire d e he
    obtain ⟨t,⟨ht,tm⟩,uq⟩ := h.2 f fg
    refine ⟨wires d t,⟨mem_image_of_mem _ ht,(mem_wires d t f).mpr tm⟩,?_⟩
    rintro P ⟨pm,contains⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp pm
    exact congrArg (wires d) (uq s ⟨hs,(mem_wires d s f).mp contains⟩)

def wirePartsEquiv {n m} (d : Labels n m) (G : Board n) (xs : List (Tile n)) :
    Parts G xs ≃ Partitions (graph d G) (xs.map (vertices d)) where
  toFun := writeParts d
  invFun := readParts d
  left_inv B := by
    classical
    apply Subtype.ext
    ext t
    change t∈univ.filter (fun s => valid G s ∧ wires d s∈B.val.image (wires d)) ↔ _
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨vt,s,hs,eq⟩
      exact wires_inj d (B.prop.1.1 _ hs) vt eq ▸ hs
    · exact fun ht => ⟨B.prop.1.1 t ht,t,ht,rfl⟩
  right_inv p := by
    classical
    apply Subtype.ext
    ext P
    change P∈(univ.filter (fun s => valid G s ∧ wires d s∈p.val)).image (wires d) ↔ _
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨t,⟨_,ht⟩,rfl⟩
      exact ht
    · intro hp
      obtain ⟨a,ha,eq⟩ := p.prop.2.1 P hp
      obtain ⟨t,vt,ht⟩ := normalize_path d a ha
      exact ⟨t,⟨vt,(eq.trans ht) ▸ hp⟩,(eq.trans ht).symm⟩

abbrev FreeTables {n} (G : Board n) :=
  Tables G (fun c => ∀ t∈([] : List (Tile n)),valid G t ∧ colored c t)

def colorTable {n m} (d : Labels n m) (G : Board n) (reg : cubic G)
    (C : (graph d G).lineGraph.Coloring (Fin 3)) : FreeTables G := by
  classical
  let c (e : Edge n) := if h : e∈G then C (edgeIndex d G ⟨e,h⟩) else 0
  refine ⟨c,(proper_iff G c reg).mp ?_,by simp,?_⟩
  · intro e he z hz ne share
    have adj := (incident_ends d G ⟨e,he⟩ ⟨z,hz⟩).mpr ⟨fun eq => ne (congrArg Subtype.val eq),share⟩
    simpa [c,he,hz] using C.valid adj
  · intro e h
    simp [c,h]

def lineColor {n m} (d : Labels n m) (G : Board n) (reg : cubic G)
    (c : FreeTables G) : (graph d G).lineGraph.Coloring (Fin 3) := by
  let f := edgeIndex d G
  have legal := (proper_iff G c.val reg).mpr c.prop.1
  exact Coloring.mk (fun v => c.val (f.symm v).val) (by
    intro v w adj
    obtain ⟨a,rfl⟩ := f.surjective v
    obtain ⟨b,rfl⟩ := f.surjective w
    obtain ⟨ne,share⟩ := (incident_ends _ _ _ _).mp adj
    simpa using legal a.val a.prop b.val b.prop (fun eq => ne (Subtype.ext eq)) share)

def freeColorEquiv {n m} (d : Labels n m) (G : Board n) (reg : cubic G) :
    (graph d G).lineGraph.Coloring (Fin 3) ≃ FreeTables G where
  toFun := colorTable d G reg
  invFun := lineColor d G reg
  left_inv C := by
    ext e
    obtain ⟨z,rfl⟩ := (edgeIndex d G).surjective e
    simp [lineColor,colorTable,Coloring.mk]
  right_inv c := by
    apply Subtype.ext
    funext e
    by_cases h : e∈G
    · simp [colorTable,lineColor,Coloring.mk,h]
    · simp [colorTable,h,c.prop.2.2 _ h]

/-- The identity graph transformation preserves exact solution counts for empty
prescriptions, using Mathlib's named edge colorings and the original unordered edge sets. -/
def unmarkedEquiv {n m} (d : Labels n m) (G : Board n) (reg : cubic G) :
    (graph d G).lineGraph.Coloring (Fin 3) ≃ Partitions (graph d G) [] :=
  (freeColorEquiv d G reg).trans ((pathEquiv G [] reg).trans (wirePartsEquiv d G []))

theorem unmarked_counts {n m} (d : Labels n m) (G : Board n) (reg : cubic G) :
    Nat.card ((graph d G).lineGraph.Coloring (Fin 3))=Nat.card (Partitions (graph d G) []) :=
  Nat.card_congr (unmarkedEquiv d G reg)

end
end PathExtension.PlanarCube.Counting
#print axioms PathExtension.PlanarCube.Counting.unmarked_counts

