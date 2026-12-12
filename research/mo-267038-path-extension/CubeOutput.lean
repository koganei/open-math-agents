import CubeGraft
namespace PathExtension.PlanarCube
open Finset OMA.S_mo_267038
noncomputable section
instance socketFintype {n} {M : Board n} (v : Vertex M) : Fintype (Socket v) :=
  match v with
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr _ => inferInstanceAs (Fintype (Fin 4))

theorem degree_three {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N)
    (right : Bool) (v : Vertex M) : (sideSet (indexed f (joined G M)) right (f v)).card=3 := by
  classical
  rw [side_card]
  let S := (univ : Finset (Fin N)).filter (fun w => direction right (f v) w∈indexed f (joined G M))
  let T := (univ : Finset (Socket v)).filter (available G right v)
  have edge (w : Fin N) : w∈S ↔ ∃ k,available G right v k ∧ f (wireTo M right v k)=w := by
    have h := neighbors G M sub right v (f.symm w)
    cases right <;> simpa [S,direction,←f.eq_symm_apply] using h
  have sizes : T.card=S.card := by
    apply card_bij (fun k _ => f (wireTo M right v k))
    · intro k hk
      exact (edge _).mpr ⟨k,(mem_filter.mp hk).2,rfl⟩
    · exact fun i _ j _ eq => wire_inj M right v (f.injective eq)
    · intro w hw
      obtain ⟨k,hk,eq⟩ := (edge w).mp hw
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,eq⟩
  change S.card=3
  rw [←sizes]
  cases v with
  | inl i =>
    cases right
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction false i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G false i).symm.trans (hg.1 i)
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction true i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G true i).symm.trans (hg.2 i)
  | inr p =>
    obtain ⟨s,i⟩ := p
    have three : ∀ a : Fin 4, ((univ : Finset (Fin 4)).filter (fun b => a≠b)).card=3 := by decide +kernel
    calc
      T.card = ((univ : Finset (Fin 4)).filter (fun b => i≠b)).card := by
        congr 1
        ext w
        exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
          fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
      _ = 3 := three i

theorem cube_cubic {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N) :
    cubic (indexed f (joined G M)) := by
  constructor
  · intro v; simpa [sideSet] using degree_three G M sub hg f false (f.symm v)
  · intro v; simpa [sideSet] using degree_three G M sub hg f true (f.symm v)

def markTile {n N} {M : Board n} (f : Vertex M ≃ Fin N) (s : M) (k : Fin 3) : Tile N :=
  ⟨f (.inr (s,(pin k).left)),f (.inr (s,(pin k).right)),f (.inr (s,(pin k).leftEnd)),f (.inr (s,(pin k).rightEnd))⟩

theorem mark_leg {n N} {M : Board n} (f : Vertex M ≃ Fin N) (s : M) (k i : Fin 3) :
    leg (markTile f s k) i=(f (.inr (s,(leg (pin k) i).1)),f (.inr (s,(leg (pin k) i).2))) := by fin_cases i <;> rfl

theorem mark_good {n N} (G M : Board n) (f : Vertex M ≃ Fin N) (s : M) (k : Spin) :
    valid (indexed f (joined G M)) (markTile f s k) := by
  obtain ⟨left,right⟩ := pin_vertices k
  refine ⟨fun e => left (by simpa [markTile] using f.injective e),
    fun e => right (by simpa [markTile] using f.injective e),?_⟩
  intro i
  rw [mark_leg,indexed_mem]
  simpa only [Equiv.symm_apply_apply,joined,true_and] using pin_inside k i

def requests {n N} {M : Board n} (f : Vertex M ≃ Fin N) (wanted : M → Fin 3) :=
  (univ : Finset M).toList.map (fun s => markTile f s (wanted s))

/-- Correctness of the complete graph construction against the project's actual path language. -/
theorem extends_iff {n N m} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3)
    (f : Vertex M ≃ Fin N) (d : Labels N m) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
      Extends (graph d (indexed f (joined G M))) ((requests f wanted).map (vertices d)) := by
  rw [equivalence G M sub wanted,original_coloring d _ _ (cube_cubic G M sub hg f)]
  constructor
  · rintro ⟨C,hc,pins⟩
    let c (e : Edge N) := C (f.symm e.1) (f.symm e.2)
    refine ⟨c,(indexed_latin f _ c).mpr (by simpa [c] using hc),?_⟩
    intro t ht
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    refine ⟨mark_good ..,?_⟩
    intro i
    simpa [c,mark_leg,face] using (show (face C s) _ _=i from pins s i)
  · rintro ⟨c,hc,pins⟩
    refine ⟨_,(indexed_latin f _ c).mp hc,?_⟩
    intro s i
    have mem : markTile f s (wanted s)∈requests f wanted := List.mem_map.mpr ⟨s,by simp,rfl⟩
    simpa only [mark_leg,face] using (pins _ mem).2 i
def word {n N} (G M : Board n) (wanted : M → Fin 3) (f : Vertex M ≃ Fin N) :=
  encode (graph (halves N) (indexed f (joined G M))) ((requests f wanted).map (vertices (halves N)))

/-- The explicit gadget produces a yes word for the registered language exactly on the extendible precolorings. -/
theorem word_iff {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3) (f : Vertex M ≃ Fin N) :
    Recognition (word G M wanted f) ↔ ∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s := by
  rw [word,recognition_encode,←extends_iff G M sub hg wanted f]
  have reg := cube_cubic G M sub hg f
  exact ⟨fun h => h.2.2,fun h => ⟨graph_degree _ _ reg (labels_cover N),no_bridges _ _ reg,h⟩⟩
theorem separate_blocks {n N m} {M : Board n} (f : Vertex M ≃ Fin N) (d : Labels N m)
    {s t : M} (ne : s≠t) (c k : Fin 3) (i j : Fin 4) :
    vertices d (markTile f s c) i≠vertices d (markTile f t k) j := by
  have diff (a b : Fin 4) : f (.inr (s,a))≠f (.inr (t,b)) :=
    fun h => ne (congrArg Prod.fst (Sum.inr.inj (f.injective h)))
  fin_cases i <;> fin_cases j <;> intro h
  all_goals first
    | exact diff _ _ (d.li h)
    | exact diff _ _ (d.ri h)
    | exact d.apart _ _ h
    | exact d.apart _ _ h.symm

theorem order {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N) :
    N=n+4*M.card ∧ N≤13*n := by
  have h := Fintype.card_congr f
  have size : N=n+M.card*4 := by simpa [Vertex] using h.symm
  have card := (card_le_card sub).trans_eq (cubic_card hg)
  exact ⟨by omega,by omega⟩

theorem promise {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Spin) (f : Vertex M ≃ Fin N) :
    promised (word G M wanted f) := by
  let E := indexed f (joined G M)
  let d := halves N
  have reg := cube_cubic G M sub hg f
  let ps := (requests f wanted).map (vertices d)
  refine ⟨_,graph d E,ps,rfl,graph_degree _ _ reg (labels_cover _),no_bridges _ _ reg,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    exact path_valid _ (mark_good _ _ _ s _)
  · change (((univ : Finset M).toList.map (fun s => markTile f s (wanted s))).map (vertices d)).Pairwise _
    rw [List.map_map,List.pairwise_map]
    exact (Finset.nodup_toList _).imp (fun h i j => separate_blocks f d h _ _ i j)

end
end PathExtension.PlanarCube
#print axioms PathExtension.PlanarCube.word_iff
#print axioms PathExtension.PlanarCube.promise
