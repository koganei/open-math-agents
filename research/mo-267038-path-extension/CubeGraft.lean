import PlanarCube
namespace PathExtension.PlanarCube
open Finset
abbrev Vertex {n} (M : Board n) := Fin n ⊕ (M × Fin 4)
abbrev Socket {n} {M : Board n} : Vertex M → Type
  | .inl _ => Fin n
  | .inr _ => Fin 4

def joined {n} (G M : Board n) : Vertex M → Vertex M → Prop
  | .inl i,.inl j => (i,j)∈G ∧ (i,j)∉M
  | .inl i,.inr (s,j) => i=s.val.1 ∧ j=1
  | .inr (s,i),.inl j => j=s.val.2 ∧ i=0
  | .inr (s,i),.inr (t,j) => s=t ∧ inside i j

def wireTo {n} (M : Board n) (right : Bool) (v : Vertex M) : Socket v → Vertex M :=
  match v with
  | .inl i => fun j =>
    let e : Edge n := if right then (j,i) else (i,j)
    if h : e∈M then .inr (⟨e,h⟩,if right then 0 else 1) else .inl j
  | .inr (s,i) => fun j =>
    if (if right then hole j i else hole i j) then .inl (if right then s.val.1 else s.val.2) else .inr (s,j)

def available {n} {M : Board n} (G : Board n) (right : Bool) (v : Vertex M) : Socket v → Prop :=
  match v with
  | .inl i => fun j => (if right then (j,i) else (i,j))∈G
  | .inr (_,i) => fun j => i≠j

theorem wire_inj {n} (M : Board n) (right : Bool) (v : Vertex M) : Function.Injective (wireTo M right v) := by
  cases v with
  | inl i =>
    intro j k eq
    cases right <;> simp only [wireTo,Bool.false_eq_true,if_false,if_true] at eq <;>
      split at eq <;> split at eq <;> simp_all
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    intro j k eq
    cases right <;> simp only [wireTo,Bool.false_eq_true,if_false,if_true] at eq <;>
      split at eq <;> split at eq <;> simp_all [hole]

theorem neighbors {n} (G M : Board n) (sub : M⊆G) (right : Bool) (v w : Vertex M) :
    (if right then joined G M w v else joined G M v w) ↔ ∃ j,available G right v j ∧ wireTo M right v j=w := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨edge,off⟩
          exact ⟨j,edge,by simp [off]⟩
        · rintro ⟨k,edge,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨edge,by assumption⟩
    | inr pair =>
      obtain ⟨⟨⟨u,z⟩,mem⟩,k⟩ := pair
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,sub mem,by simp [mem]⟩
        · rintro ⟨j,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,rfl⟩
          · contradiction
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    cases w with
    | inl j =>
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      · constructor
        · rintro ⟨rfl,rfl⟩; exact ⟨1,(by decide : (0 : Fin 4)≠1),rfl⟩
        · rintro ⟨k,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,(by simpa [hole] using ‹hole i k=true› : i=0 ∧ k=1).1⟩
          · contradiction
      · constructor
        · rintro ⟨rfl,rfl⟩; exact ⟨0,(by decide : (1 : Fin 4)≠0),rfl⟩
        · rintro ⟨k,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,(by simpa [hole] using ‹hole k i=true› : k=0 ∧ i=1).2⟩
          · contradiction
    | inr pair =>
      obtain ⟨t,j⟩ := pair
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      · constructor
        · rintro ⟨rfl,ne,off⟩; exact ⟨j,ne,by simp [off]⟩
        · rintro ⟨k,ne,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨rfl,ne,by simpa using ‹¬hole i j=true›⟩
      · constructor
        · rintro ⟨rfl,ne,off⟩; exact ⟨j,ne.symm,by simp [off]⟩
        · rintro ⟨k,ne,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨rfl,ne.symm,by simpa using ‹¬hole j i=true›⟩

theorem slotLaw {n} (G M : Board n) (sub : M⊆G) (C : Vertex M → Vertex M → Spin) :
    legalPaint (joined G M) C ↔
      (∀ v,onceOn (available G false v) (fun j => C v (wireTo M false v j))) ∧
      ∀ v,onceOn (available G true v) (fun i => C (wireTo M true v i) v) := by
  apply and_congr <;> apply forall_congr' <;> intro v
  · exact once_transport _ (wire_inj M false v) _ _ (neighbors G M sub false v) _
  · exact once_transport _ (wire_inj M true v) _ _ (neighbors G M sub true v) _

theorem cubeRow (i : Fin 4) (f : Fin 4 → Spin) :
    onceOn (i≠·) f ↔ distinct (fun t => f (nbr i t)) := by
  have inj : Function.Injective (nbr i) := fun a b h => by simpa only [rank_nbr] using congrArg (rank i) h
  have ran (j : Fin 4) : i≠j ↔ ∃ t,True ∧ nbr i t=j :=
    ⟨fun ne => ⟨rank i j,trivial,nbr_rank i j ne⟩,fun ⟨t,_,eq⟩ => eq ▸ nbr_ne i t⟩
  exact (once_transport (nbr i) inj (fun _ => True) _ ran f).trans (perm3_iff _)

def face {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) : Face :=
  fun i j => C (.inr (s,i)) (.inr (s,j))

def leftPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) := C (.inr (s,0)) (.inl s.val.2)
def rightPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) := C (.inl s.val.1) (.inr (s,1))

theorem rowPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) (i j : Fin 4) :
    C (.inr (s,i)) (wireTo M false (.inr (s,i)) j)=fill (face C s) (leftPort C s) i j := by
  by_cases e : hole i j=true
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=1 := by simpa [hole] using e
    rfl
  · simp [wireTo,fill,e,face]

theorem colPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) (i j : Fin 4) :
    C (wireTo M true (.inr (s,j)) i) (.inr (s,j))=fill (face C s) (rightPort C s) i j := by
  by_cases e : hole i j=true
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=1 := by simpa [hole] using e
    rfl
  · simp [wireTo,fill,e,face]

theorem legalFace {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (s : M) : legal (face C s) (leftPort C s) (rightPort C s) := by
  obtain ⟨rows,cols⟩ := (slotLaw G M sub C).mp law
  constructor
  · intro i
    simpa only [rowPort] using (cubeRow i _).mp (rows (.inr (s,i)))
  · intro j
    simpa only [colPort] using (cubeRow j _).mp (cols (.inr (s,j)))

def original {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (e : Edge n) :=
  C (.inl e.1) (wireTo M false (.inl e.1) e.2)

theorem readColumn {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (i j : Fin n) :
    original C (i,j)=C (wireTo M true (.inl j) i) (.inl j) := by
  by_cases h : (i,j)∈M
  · have eq := (recover (legalFace sub law (⟨(i,j),h⟩:M))).1.symm
    simpa [leftPort,rightPort,original,wireTo,h] using eq
  · simp [original,wireTo,h]

def color {n} (M : Board n) (c : Edge n → Spin) : Vertex M → Vertex M → Spin
  | .inl i,.inl j => c (i,j)
  | .inl _,.inr (s,_) => c s.val
  | .inr (s,_),.inl _ => c s.val
  | .inr (s,i),.inr (_,j) => sample (c s.val) i j

theorem colorOld {n} (M : Board n) (c : Edge n → Spin) (i j : Fin n) :
    original (color M c) (i,j)=c (i,j) ∧ color M c (wireTo M true (.inl j) i) (.inl j)=c (i,j) := by
  by_cases h : (i,j)∈M <;> simp [original,color,wireTo,h]

theorem colorLegal {n} {G M : Board n} (sub : M⊆G) {c : Edge n → Spin} (hc : latin G c) :
    legalPaint (joined G M) (color M c) := by
  have base := (base_legal G c).mp hc
  apply (slotLaw G M sub _).mpr
  constructor
  · intro v
    cases v with
    | inl i =>
      change onceOn (fun j => (i,j)∈G) (fun j => original (color M c) (i,j))
      simpa only [fun j => (colorOld M c i j).1] using base.1 i
    | inr p =>
      obtain ⟨s,i⟩ := p
      apply (cubeRow i _).mpr
      simp only [rowPort]
      exact (construct (c s.val)).1.1 i
  · intro v
    cases v with
    | inl j =>
      change onceOn (fun i => (i,j)∈G) (fun i => color M c (wireTo M true (.inl j) i) (.inl j))
      simpa only [fun i => (colorOld M c i j).2] using base.2 j
    | inr p =>
      obtain ⟨s,j⟩ := p
      apply (cubeRow j _).mpr
      simp only [colPort]
      exact (construct (c s.val)).1.2 j

/-- Every precolored source edge is simulated by one wholly internal P4 in its own cube. -/
theorem equivalence {n} (G M : Board n) (sub : M⊆G) (wanted : M → Spin) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
    ∃ C,legalPaint (joined G M) C ∧ ∀ s : M,marked (face C s) (wanted s) := by
  constructor
  · rintro ⟨c,lc,pre⟩
    exact ⟨color M c,colorLegal sub lc,fun s => by
      change marked (sample (c s.val)) (wanted s)
      rw [pre]
      exact (construct (wanted s)).2⟩
  · rintro ⟨C,lc,marks⟩
    obtain ⟨rows,cols⟩ := (slotLaw G M sub C).mp lc
    refine ⟨original C,(base_legal ..).mpr ⟨fun i => rows (.inl i),fun j => ?_⟩,?_⟩
    · simp only [readColumn sub lc]
      exact cols (.inl j)
    · intro s
      have h := recover (legalFace sub lc s)
      have forced := h.1.symm.trans ((h.2 _ (marks s)).1)
      obtain ⟨⟨i,j⟩,mem⟩ := s
      simpa [original,wireTo,rightPort,mem] using forced

end PathExtension.PlanarCube
