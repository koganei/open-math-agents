import Triples
namespace OrderedSwaps.Table
open OrderedSwaps.Search OMA.S_mo_464686
def line {n} (T : Grid n) (left : Bool) (i j : Fin n) := if left then T i j else T j i
def active (w : Word) (left : Bool) (i j : ℕ) := if left then value w i j 0 else value w j i 0
def mark (w : Word) (left : Bool) (i j : ℕ) := if left then pinNumber w i j else 0
def suitable (w : Word) (left : Bool) (i k c : ℕ) :=
  let v := coord (dimension w) k c
  active w left i v && (decide (mark w left i v=0) || decide (mark w left i v=c+1))
def distinct3 (f : ℕ → ℕ) := decide (f 0≠f 1) && decide (f 0≠f 2) && decide (f 1≠f 2)
def candidate (w : Word) (left : Bool) (i k : ℕ) :=
  distinct3 (coord (dimension w) k) && (List.range 3).all (suitable w left i k)
def limit (w : Word) := dimension w*(dimension w*dimension w)
def choice (w : Word) (left : Bool) (i : ℕ) := pick (limit w) (candidate w left i)
def allRows (w : Word) := (List.range (dimension w)).all fun i =>
  decide (choice w true i<limit w) && decide (choice w false i<limit w)

theorem pin_iff (c : Cell) (b : Fin 3) :
    pinValue c=0 ∨ pinValue c=b.val+1 ↔ ∀ k,c=some (some k) → k=b := by
  rcases c with _|(_|k)
  · simp [pinValue]
  · simp [pinValue]
  · fin_cases k <;> fin_cases b <;> decide

theorem distinct_iff {n} (g : Fin 3 → Fin n) :
    (g 0≠g 1 ∧ g 0≠g 2 ∧ g 1≠g 2) ↔ Function.Injective g := by
  constructor
  · rintro ⟨a,b,c⟩ i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro h
    exact ⟨fun eq => (by decide : (0 : Fin 3)≠1) (h eq),
      fun eq => (by decide : (0 : Fin 3)≠2) (h eq),fun eq => (by decide : (1 : Fin 3)≠2) (h eq)⟩

theorem eligible {n} (T : Grid n) (left : Bool) (i : Fin n) (j : Fin (n*(n*n))) (c : Fin 3) :
    suitable (encode n T) left i.val j.val c.val=true ↔
      (line T left i (triple j c)).isSome=true ∧
      (left=true → ∀ b,line T left i (triple j c)=some (some b) → b=c) := by
  cases left <;> simp [suitable,dimension_eq,coord_eq,active,mark,line,pin_eq,live_eq,pin_iff]

theorem candidate_eq {n} (T : Grid n) (left : Bool) (i : Fin n) (j : Fin (n*(n*n))) :
    candidate (encode n T) left i.val j.val=true ↔ good left (line T left i) (triple j) := by
  have d : distinct3 (coord n j.val)=true ↔ Function.Injective (triple j) := by
    simp only [distinct3,Bool.and_eq_true,decide_eq_true_eq,
      show coord n j.val 0=_ from coord_eq j 0,show coord n j.val 1=_ from coord_eq j 1,
      show coord n j.val 2=_ from coord_eq j 2]
    have ne (a b : Fin n) : a.val≠b.val ↔ a≠b :=
      ⟨fun h eq => h (congrArg Fin.val eq),fun h eq => h (Fin.ext eq)⟩
    rw [ne,ne,ne]
    exact and_assoc.trans (distinct_iff (triple j))
  simp only [candidate,Bool.and_eq_true,dimension_eq,d,List.all_eq_true,List.mem_range,good]
  constructor
  · rintro ⟨inj,all⟩
    have h (k : Fin 3) := (eligible T left i j k).mp (all _ k.isLt)
    exact ⟨inj,fun k => (h k).1,fun hl k => (h k).2 hl⟩
  · rintro ⟨inj,used,pins⟩
    exact ⟨inj,fun k hk => (eligible T left i j ⟨k,hk⟩).mpr ⟨used _,fun h => pins h _⟩⟩

theorem choice_iff {n} (T : Grid n) (left : Bool) (i : Fin n) :
    choice (encode n T) left i.val<limit (encode n T) ↔ ∃ g,good left (line T left i) g := by
  rw [choice,pick_iff]
  simp only [limit,dimension_eq]
  constructor
  · rintro ⟨j,hj,ok⟩
    exact ⟨_,(candidate_eq T left i ⟨j,hj⟩).mp ok⟩
  · rintro ⟨g,ok⟩
    exact ⟨(pack g).val,(pack g).isLt,(candidate_eq T left i (pack g)).mpr (by rwa [triple_pack])⟩

theorem success {n} (T : Grid n) (deg : cubic T) (answer : possible T) : allRows (encode n T)=true := by
  obtain ⟨f,rows,_⟩ := answer
  simp only [allRows,dimension_eq,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro i hi
  exact ⟨(choice_iff T true ⟨i,hi⟩).mpr (pinned_triple _ (deg.1 _) _ (rows _)),
    (choice_iff T false ⟨i,hi⟩).mpr (any_triple _ (deg.2 _))⟩
end OrderedSwaps.Table

