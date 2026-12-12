import StreamMachine
namespace PathExtension.Stream
open Turing TM2 StateTransition
variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)

def scan_run (s : S) (xs : List X) (a : List Y) :
    EvalsToInTime (machine f).step (cfg (some (scan s)) (none,none) xs a [])
      (some (cfg (some drain) (none,none) [] ((runFrom f s xs).reverse++a) [])) (2*xs.length+2) := by
  induction xs generalizing s a with
  | nil =>
    exact PairMachine.prepend (read_step f s [] a) (PairMachine.oneStep (end_step f s a))
  | cons x xs ih =>
    have tail := ih (f.action s x).2 ((f.action s x).1.reverse++a)
    have steps := PairMachine.prepend (read_step f s (x::xs) a) (PairMachine.prepend (emit_step f s x xs a) tail)
    simpa [FinTM2.Cfg,runFrom,List.reverse_append,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def drain_run (a y : List Y) :
    EvalsToInTime (machine f).step (cfg (some drain) (none,none) [] a y)
      (some (haltList (machine f) (a.reverse++y))) (2*a.length+2) := by
  induction a generalizing y with
  | nil =>
    rw [←finished]
    exact PairMachine.prepend (drain_step f [] y) (PairMachine.oneStep (done_step f y))
  | cons z a ih =>
    have steps := PairMachine.prepend (drain_step f (z::a) y) (PairMachine.prepend (put_step f z a y) (ih (z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def fullRun (xs : List X) : TM2OutputsInTime (machine f) xs (some (run f xs))
    (2*xs.length+2*(run f xs).length+4) := by
  have head := scan_run f f.initial xs []
  have tail := drain_run f (run f xs).reverse []
  simp only [List.append_nil] at head
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at tail
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start]
  have h := EvalsToInTime.trans _ _ _ _ _ _ head tail
  convert h using 1
  omega

def packet (s : S) : Option X → List Y
  | none => f.finish s
  | some x => (f.action s x).1

noncomputable def width : ℕ := Finset.univ.sup (fun (p : S × Option X) => (packet f p.1 p.2).length)

omit [Fintype Y] in
theorem packet_bound (s : S) (x : Option X) : (packet f s x).length≤width f :=
  Finset.le_sup (f:=fun (p : S × Option X) => (packet f p.1 p.2).length) (Finset.mem_univ (s,x))

omit [Fintype Y] in
theorem length_bound (s : S) (xs : List X) : (runFrom f s xs).length≤width f*(xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [runFrom,packet] using packet_bound f s none
  | cons x xs ih =>
    have A := packet_bound f s (some x)
    have B := ih (f.action s x).2
    simpa [runFrom,packet,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add A B

/-- Each input letter and each output letter costs two transitions. The finite rule table
bounds the total output by the largest packet times one more than the input length. -/
noncomputable def compiler : TM2ComputableInPolyTime id id (run f) where
  tm := machine f
  inputAlphabet := Equiv.refl X
  outputAlphabet := Equiv.refl Y
  time := 2*Polynomial.X+2*(Polynomial.C (width f)*(Polynomial.X+1))+4
  outputsFun xs := by
    change TM2OutputsInTime (machine f) (xs.map id) (some ((run f xs).map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun f xs
    refine {r with steps_le_m := r.steps_le_m.trans ?_}
    have h := length_bound f f.initial xs
    change (run f xs).length≤_ at h
    simp
    omega

end PathExtension.Stream

