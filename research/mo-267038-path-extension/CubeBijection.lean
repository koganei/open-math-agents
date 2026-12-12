import CubeCounting
namespace PathExtension.PlanarCube.Counting
open Finset
noncomputable section

abbrev Source {n} (G M : Board n) (wanted : M → Spin) := Tables G (fun c => ∀ s : M, c s.val=wanted s)
abbrev Target {n N} (G M : Board n) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :=
  Tables (indexed f (joined G M)) (fun C => ∀ t∈requests f wanted,valid (indexed f (joined G M)) t ∧ colored C t)

def lift {n N} {M : Board n} (f : Vertex M ≃ Fin N) (c : Edge n → Spin) (e : Edge N) :=
  color M c (f.symm e.1) (f.symm e.2)
def pull {n N} {M : Board n} (f : Vertex M ≃ Fin N) (C : Edge N → Spin) (u v : Vertex M) := C (f u,f v)

theorem socketEdge {n} (G M : Board n) (sub : M⊆G) {i j : Fin n} (he : (i,j)∈G) :
    joined G M (.inl i) (wireTo M false (.inl i) j) :=
  (neighbors G M sub false _ _).mpr ⟨j,he,rfl⟩

theorem encode_edge {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {u v : Vertex M} (h : joined G M u v) :
    (f u,f v)∈indexed f (joined G M) := by simpa using h

def lift_table {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin)
    (c : Source G M wanted) : Target G M f wanted := by
  let E := indexed f (joined G M)
  let raw := lift f c.val
  have on (e) (he : e∈E) : raw e=bounded E raw e := by simp [bounded,he]
  have lc : latin E raw := (indexed_latin f _ raw).mpr (by simpa [raw,lift] using colorLegal sub c.prop.1)
  refine ⟨bounded E raw,(latin_congr E on).mp lc,?_,fun e he => by simp [bounded,E,he]⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  have good := mark_good G M f s (wanted s)
  refine ⟨good,fun i => (on _ (good.2.2 i)).symm.trans ?_⟩
  have fixed := ((construct (wanted s)).2 i)
  simpa only [raw,lift,mark_leg,Equiv.symm_apply_apply,color,c.prop.2.1] using fixed

theorem pull_law {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {wanted : M → Spin} (C : Target G M f wanted) :
    legalPaint (joined G M) (pull f C.val) := (indexed_latin f _ _).mp C.prop.1

theorem pull_marks {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {wanted : M → Spin} (C : Target G M f wanted) :
    ∀ s,marked (face (pull f C.val) s) (wanted s) := by
  intro s i
  have mem : markTile f s (wanted s)∈requests f wanted := List.mem_map.mpr ⟨s,by simp,rfl⟩
  simpa only [mark_leg,face,pull] using (C.prop.2.1 _ mem).2 i

def read_table {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin)
    (C : Target G M f wanted) : Source G M wanted := by
  let raw := original (pull f C.val)
  have law := pull_law f C
  have slots := (slotLaw G M sub _).mp law
  have lr : latin G raw := by
    apply (base_legal ..).mpr
    refine ⟨fun i => slots.1 (.inl i),fun j => ?_⟩
    simp only [raw,readColumn sub law]
    exact slots.2 (.inl j)
  refine ⟨bounded G raw,(latin_congr G (fun e he => by simp [bounded,he])).mp lr,?_,fun e off => by simp [bounded,off]⟩
  intro s
  rw [bounded,if_pos (sub s.prop)]
  exact original_forced sub law wanted (pull_marks f C) s

theorem same_color {n} {G M : Board n} (sub : M⊆G) (a b : Edge n → Spin) (eq : ∀ e,e∈G → a e=b e)
    (u v : Vertex M) (edge : joined G M u v) : color M a u v=color M b u v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact eq _ edge.1
    | inr p => exact eq _ (sub p.1.prop)
  | inr p =>
    cases v with
    | inl j => exact eq _ (sub p.1.prop)
    | inr q => exact congrArg (fun k => sample k p.2 q.2) (eq _ (sub p.1.prop))

/-- The reduction preserves the number of solutions, with colors named and the
bipartition fixed. The equivalence counts each unused matrix entry exactly once. -/
def tableEquiv {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Source G M wanted ≃ Target G M f wanted where
  toFun := lift_table G M sub f wanted
  invFun := read_table G M sub f wanted
  left_inv c := by
    apply Subtype.ext
    funext e
    by_cases he : e∈G
    · obtain ⟨i,j⟩ := e
      let v := wireTo M false (.inl i) j
      have hit : (f (.inl i),f v)∈indexed f (joined G M) := encode_edge f (socketEdge G M sub he)
      change bounded G _ (i,j)=_
      rw [bounded,if_pos he]
      change bounded (indexed f (joined G M)) (lift f c.val) (f (.inl i),f v)=_
      rw [bounded,if_pos hit]
      simpa only [lift,Equiv.symm_apply_apply,original,v] using (colorOld M c.val i j).1
    · exact ((read_table G M sub f wanted (lift_table G M sub f wanted c)).prop.2.2 e he).trans (c.prop.2.2 e he).symm
  right_inv C := by
    apply Subtype.ext
    funext e
    by_cases he : e∈indexed f (joined G M)
    · let u := f.symm e.1
      let v := f.symm e.2
      have edge : joined G M u v := (indexed_mem f _ _ _).mp he
      let p := pull f C.val
      change bounded (indexed f (joined G M)) _ e=_
      rw [bounded,if_pos he]
      change color M (bounded G (original p)) u v=C.val e
      rw [same_color sub _ (original p) (fun a ha => by simp [bounded,ha]) u v edge]
      have fixed := repaint_edges sub (pull_law f C) wanted (pull_marks f C) u v edge
      simpa only [p,pull,u,v,Equiv.apply_symm_apply] using fixed.symm
    · exact ((lift_table G M sub f wanted (read_table G M sub f wanted C)).prop.2.2 e he).trans (C.prop.2.2 e he).symm

def partitionEquiv {n N} (G M : Board n) (sub : M⊆G) (reg : cubic G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Source G M wanted ≃ Parts (indexed f (joined G M)) (requests f wanted) :=
  (tableEquiv G M sub f wanted).trans (pathEquiv _ _ (cube_cubic G M sub reg f))

theorem equal_counts {n N} (G M : Board n) (sub : M⊆G) (reg : cubic G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Nat.card (Source G M wanted)=Nat.card (Parts (indexed f (joined G M)) (requests f wanted)) :=
  Nat.card_congr (partitionEquiv G M sub reg f wanted)

end
end PathExtension.PlanarCube.Counting
#print axioms PathExtension.PlanarCube.Counting.equal_counts
