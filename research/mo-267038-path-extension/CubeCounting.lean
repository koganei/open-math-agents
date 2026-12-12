import CubeOutput
namespace PathExtension.PlanarCube.Counting
open Finset
noncomputable section

def Tables {n} (G : Board n) (pre : (Edge n → Spin) → Prop) :=
  {c : Edge n → Spin // latin G c ∧ pre c ∧ ∀ e,e∉G → c e=0}

def Parts {N} (E : Board N) (xs : List (Tile N)) :=
  {B : Finset (Tile N) // tiling E B ∧ xs.toFinset⊆B}

def bounded {n} (G : Board n) (c : Edge n → Spin) (e : Edge n) : Spin := if e∈G then c e else 0

theorem once_congr {α : Type} {ok : α → Prop} {c d : α → Spin} (eq : ∀ a,ok a → c a=d a) :
    onceOn ok c ↔ onceOn ok d := by
  unfold onceOn
  apply forall_congr' fun k => existsUnique_congr fun a => and_congr_right fun ha => by rw [eq a ha]

theorem latin_congr {n} (G : Board n) {c d : Edge n → Spin} (eq : ∀ e,e∈G → c e=d e) :
    latin G c ↔ latin G d := by
  rw [base_legal,base_legal]
  apply and_congr <;> apply forall_congr' <;> intro i
  · exact once_congr (fun j hj => eq _ hj)
  · exact once_congr (fun j hj => eq _ hj)

def fromColor {n} {E : Board n} {xs : List (Tile n)}
    (c : Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t)) : Parts E xs := by
  classical
  let B := univ.filter (fun t => valid E t ∧ colored c.val t)
  refine ⟨B,⟨fun t h => (mem_filter.mp h).2.1,?_⟩,?_⟩
  · intro e he
    obtain ⟨t,vt,ct,k,tk⟩ := colored_cover c.prop.1 e he
    refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,ct⟩,k,tk⟩,?_⟩
    rintro s ⟨sm,j,sj⟩
    have sc := (mem_filter.mp sm).2
    exact tiles_share c.prop.1 sc.1 vt sc.2 ct (sj.trans tk.symm)
  · exact fun t ht => mem_filter.mpr ⟨mem_univ _,c.prop.2.1 t (List.mem_toFinset.mp ht)⟩

theorem fromColor_iff {n} {E : Board n} {xs : List (Tile n)}
    (c : Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t)) (t : Tile n) :
    t∈(fromColor c).val ↔ valid E t ∧ colored c.val t := by classical simp [fromColor]

def toColor {n} {E : Board n} {xs : List (Tile n)} (reg : cubic E) (B : Parts E xs) :
    Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t) := by
  let raw := tileColor B.val
  have same (e) (he : e∈E) : raw e=bounded E raw e := by simp [bounded,he]
  refine ⟨bounded E raw,(latin_congr E same).mp (color_of_tiling B.prop.1 reg),?_,?_⟩
  · intro t ht
    have mem := B.prop.2 (List.mem_toFinset.mpr ht)
    have valid := B.prop.1.1 t mem
    exact ⟨valid,fun i => (same _ (valid.2.2 i)).symm.trans (tileColor_leg B.prop.1 mem i)⟩
  · intro e off; simp [bounded,off]

/-- Every unordered path partition on this fixed bipartition corresponds to one
named 3-edge-coloring. Values away from the edge set are canonically zero. -/
def pathEquiv {n} (E : Board n) (xs : List (Tile n)) (reg : cubic E) :
    Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t) ≃ Parts E xs where
  toFun := fromColor
  invFun := toColor reg
  left_inv c := by
    apply Subtype.ext
    funext e
    by_cases he : e∈E
    · change bounded E (tileColor (fromColor c).val) e=c.val e
      rw [bounded,if_pos he]
      exact (coloring_forced (fromColor c).prop.1 (fun t ht => ((fromColor_iff c t).mp ht).2) e he).symm
    · exact ((toColor reg (fromColor c)).prop.2.2 e he).trans (c.prop.2.2 e he).symm
  right_inv B := by
    apply Subtype.ext
    ext t
    rw [fromColor_iff]
    apply (tiling_forced (toColor reg B).prop.1 B.prop.1 (fun u hu i => ?_) t).symm
    have inside := (B.prop.1.1 u hu).2.2 i
    change bounded E (tileColor B.val) (leg u i)=i
    simpa [bounded,inside] using tileColor_leg B.prop.1 hu i

theorem original_forced {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (wanted : M → Spin) (pins : ∀ s,marked (face C s) (wanted s)) :
    ∀ s : M,original C s.val=wanted s := by
  intro s
  have h := recover (legalFace sub law s)
  have eq := h.1.symm.trans ((h.2 _ (pins s)).1)
  obtain ⟨⟨i,j⟩,mem⟩ := s
  simpa [original,wireTo,rightPort,mem] using eq

theorem repaint_edges {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (wanted : M → Spin) (pins : ∀ s,marked (face C s) (wanted s)) :
    ∀ v w, joined G M v w → C v w=color M (original C) v w := by
  intro v w edge
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      obtain ⟨_,off⟩ := edge
      simp [color,original,wireTo,off]
    | inr p =>
      obtain ⟨s,j⟩ := p
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨a,b⟩,mem⟩ := s
      simp [color,original,wireTo,mem]
  | inr p =>
    obtain ⟨s,i⟩ := p
    cases w with
    | inl j =>
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨a,b⟩,mem⟩ := s
      simpa [color,wireTo,mem] using (readColumn sub law a b).symm
    | inr p =>
      obtain ⟨t,j⟩ := p
      obtain ⟨rfl,inside⟩ := edge
      have fixed := original_forced sub law wanted pins s
      have unique := ((recover (legalFace sub law s)).2 _ (pins s)).2 i j inside
      simpa only [face,color,fixed] using unique

end
end PathExtension.PlanarCube.Counting
#print axioms PathExtension.PlanarCube.Counting.pathEquiv
#print axioms PathExtension.PlanarCube.Counting.repaint_edges
