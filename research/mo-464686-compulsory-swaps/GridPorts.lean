import ChoosePorts
namespace OrderedSwaps.Table
open OrderedSwaps.Search OrderedSwaps.Ports OMA.S_mo_464686
abbrev Wire (n : ℕ) := Fin n × Fin n
def occupied {n} (T : Grid n) (x : Wire n) := (T x.1 x.2).isSome
def pins {n} (T : Grid n) (x : Wire n) := (T x.1 x.2).join
def turn {n} (left : Bool) (x : Wire n) : Wire n := if left then x else (x.2,x.1)

theorem index_ok {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :
    choice (encode n T) left i.val<n*(n*n) := by
  simp only [allRows,dimension_eq,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,limit] at yes
  cases left
  · exact (yes _ i.isLt).2
  · exact (yes _ i.isLt).1

def chosen {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :=
  triple (⟨choice (encode n T) left i.val,index_ok T yes left i⟩ : Fin (n*(n*n)))

theorem chosen_ok {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :
    good left (line T left i) (chosen T yes left i) := by
  apply (candidate_eq T left i _).mp
  have lt : choice (encode n T) left i.val<limit (encode n T) := by simpa only [limit,dimension_eq] using index_ok T yes left i
  exact (pick_spec _ _ ((pick_iff _ _).mp lt)).2

theorem line_deg {n} {T : Grid n} (reg : cubic T) (side : Bool) (i : Fin n) : (support (line T side i)).card=3 := by
  cases side
  · exact reg.2 _
  · exact reg.1 _

def family {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) (left : Bool) :
    Family (Fin n) (occupied T) where
  key x := (turn left x).1
  place i c := turn left (i,chosen T ok left i c)
  color x := colorOf (chosen T ok left (turn left x).1) (turn left x).2
  used i c := by
    cases left
    · exact (chosen_ok T ok false i).2.1 c
    · exact (chosen_ok T ok true i).2.1 c
  owner i c := by cases left <;> rfl
  code i c := by cases left <;> exact index_slot _ (chosen_ok T ok _ i).1 c
  inverse x hx := by
    obtain ⟨a,b⟩ := x
    cases left
    · exact congrArg (fun z => (z,b)) (slot_index (line_deg deg false b) (chosen_ok T ok false b) a hx)
    · exact congrArg (fun z => (a,z)) (slot_index (line_deg deg true a) (chosen_ok T ok true a) b hx)
  unused x hx := by cases left <;> exact inactive_color (chosen_ok T ok _ _) _ hx

theorem pin_join (c : Cell) (k : Fin 3) : c.join=some k ↔ c=some (some k) := by
  rcases c with _|(_|v) <;> simp

theorem seed_ok {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) :
    honors (pins T) (family T deg ok true).color := by
  rintro ⟨a,b⟩ c eq
  have h := (pin_join (T a b) c).mp eq
  let g := chosen T ok true a
  have hg := chosen_ok T ok true a
  have live : (line T true a b).isSome=true := by simp [line,h]
  have pos := slot_index (line_deg deg true a) hg b live
  exact (hg.2.2 rfl (colorOf g b) c (by rw [pos]; exact h)).symm

theorem local_inj {n} (r : Fin n → Cell) (deg : (support r).card=3) {left g} (hg : good left r g)
    (f : Fin n → Fin 3) : Function.Injective (fun k => f (g k)) ↔ ∀ i j,(r i).isSome → (r j).isSome → f i=f j → i=j := by
  constructor
  · intro hi i j ei ej eq
    obtain ⟨a,rfl⟩ := covers deg hg _ ei
    obtain ⟨b,rfl⟩ := covers deg hg _ ej
    exact congrArg g (hi eq)
  · intro h i j eq
    exact hg.1 (h _ _ (hg.2.1 _) (hg.2.1 _) eq)

theorem grid_iff {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) :
    possible T ↔ ∃ f : Wire n → Fin 3,proper (family T deg ok true) f ∧ proper (family T deg ok false) f ∧ honors (pins T) f := by
  constructor
  · rintro ⟨f,l,r⟩
    refine ⟨fun x => f x.1 x.2,fun a => (local_inj _ (line_deg deg true a) (chosen_ok T ok true a) _).2 (l a).1,
      fun b => (local_inj _ (line_deg deg false b) (chosen_ok T ok false b) _).2 (r b).1,?_⟩
    rintro ⟨a,b⟩ k h
    exact (l a).2 b k ((pin_join _ _).mp h)
  · rintro ⟨f,l,r,h⟩
    refine ⟨fun a b => f (a,b),fun a => ⟨?_,?_⟩,fun b => ⟨?_,?_⟩⟩
    · exact (local_inj _ (line_deg deg true a) (chosen_ok T ok true a) _).1 (l a)
    · intro b k hb; exact h (a,b) k ((pin_join _ _).mpr hb)
    · exact (local_inj _ (line_deg deg false b) (chosen_ok T ok false b) _).1 (r b)
    · intro a k ha; exact h (a,b) k ((pin_join _ _).mpr ha)

end OrderedSwaps.Table

