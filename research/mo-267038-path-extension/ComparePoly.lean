import CompareWords
namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type) [Fintype Y] [DecidableEq Y]

def scanRun (xs : List Y) (tail : List (Option Y)) (b : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (scan Y)) (none,none) (xs.map some++none::tail) b [])
      (some (cfg Y (some (reverseLeft Y)) (none,none) tail (xs.reverse++b) [])) (2*xs.length+2) := by
  induction xs generalizing b with
  | nil => exact PairMachine.prepend (readLeft Y (none::tail) b) (PairMachine.oneStep (separator Y tail b))
  | cons z xs ih =>
    have r := PairMachine.prepend (readLeft Y (some z::(xs.map some++none::tail)) b)
      (PairMachine.prepend (saveLeft Y z _ b) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def flipRun (b : List Y) (x : List (Option Y)) (a : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)
      (some (cfg Y (some (compare Y true)) (none,none) x [] (b.reverse++a))) (2*b.length+2) := by
  induction b generalizing a with
  | nil => exact PairMachine.prepend (readBuffer Y x [] a) (PairMachine.oneStep (beginTest Y x a))
  | cons z b ih =>
    have r := PairMachine.prepend (readBuffer Y x (z::b) a)
      (PairMachine.prepend (restore Y z x b a) (ih (z::a)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def cleanRun (a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] a)
      (some (haltList (machine Y) [ok && a.isEmpty])) (a.length+1) := by
  induction a generalizing ok with
  | nil => simpa [FinTM2.Cfg] using PairMachine.oneStep (accept Y ok)
  | cons z a ih => simpa [FinTM2.Cfg] using PairMachine.prepend (discard Y z a ok) (ih false)

def testRun (xs a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (xs.map some) [] a)
      (some (haltList (machine Y) [ok && decide (xs=a)])) (xs.length+a.length+2) := by
  induction xs generalizing a ok with
  | nil =>
    have r := PairMachine.prepend (endTest Y ok a) (cleanRun Y a.tail (ok && a.head?.isNone))
    have e : (ok && a.head?.isNone && a.tail.isEmpty)=(ok && decide ([] = a)) := by cases a <;> simp
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail])}
  | cons x xs ih =>
    let flag := ok && decide (some x=a.head?)
    have r := PairMachine.prepend (equalStep Y x ok xs a) (ih a.tail flag)
    have e : (flag && decide (xs=a.tail))=(ok && decide (x::xs=a)) := by
      cases a with
      | nil => simp [flag]
      | cons y a => simp [flag,Bool.and_assoc]; rfl
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail]; omega)}

def fullRun (a b : List Y) : TM2OutputsInTime (machine Y) (encoding Y (a,b)) (some [decide (a=b)]) (5*a.length+b.length+6) := by
  have x := scanRun Y a (b.map some) []
  have y := flipRun Y a.reverse (b.map some) []
  have z := testRun Y b a true
  simp only [List.append_nil] at x
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at y
  simp only [Bool.true_and] at z
  have ab := EvalsToInTime.trans (machine Y).step _ _ _ _ _ x y
  have r := EvalsToInTime.trans (machine Y).step _ _ _ _ _ ab z
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start,encoding]
  have eq : decide (a=b)=decide (b=a) := by by_cases h : a=b <;> simp_all [eq_comm]
  rw [eq]
  exact {r with steps_le_m := r.steps_le_m.trans (by omega)}

noncomputable def compiler : TM2ComputableInPolyTime (encoding Y) (fun b : Bool => [b]) (fun p => decide (p.1=p.2)) where
  tm := machine Y
  inputAlphabet := Equiv.refl (Option Y)
  outputAlphabet := Equiv.refl Bool
  time := 5*Polynomial.X+1
  outputsFun p := by
    obtain ⟨a,b⟩ := p
    change TM2OutputsInTime (machine Y) ((encoding Y (a,b)).map id) (some ([decide (a=b)].map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun Y a b
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encoding]; omega)}

end PathExtension.CompareWords

