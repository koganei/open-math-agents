import ThreeIff
import Clock

namespace OrderedSwaps.Cost.Layout

def other (g : Layout) (i : ℕ) := if i < g.m then g.m+i else i-g.m
def middle (g : Layout) (i j : ℕ) := g.port g.count 0 + g.pos i j
def prev (g : Layout) (i j : ℕ) :=
  if j=(g.pin i).1 then g.port i 0 else if j=(g.pin i).2 then g.port i 1 else g.middle i j
def atPort (g : Layout) (i : ℕ) :=
  [g.middle (g.other i) (g.pin (g.other i)).1,g.middle (g.other i) (g.pin (g.other i)).2]
def atMiddle (g : Layout) (i : ℕ) := (List.range g.wide).map (g.pos (i+1))
def line (g : Layout) (i : ℕ) := (List.range g.wide).map (g.prev i)
def first (g : Layout) (i : ℕ) :=
  (List.range g.wide).map fun j => (g.pos i j,g.middle i j)
def second (g : Layout) (i : ℕ) :=
  (List.range g.wide).map fun j => (g.middle i j,g.pos (i+1) j)
def layer3 (g : Layout) (i : ℕ) :=
  ((g.middle i (g.pin i).1,g.middle i (g.pin i).2)::g.first i) ++ g.second i ++
    [(g.a i,g.port i 0),(g.b i,g.port i 1)]
def ring4 (g : Layout) (i : ℕ) :=
  let a := g.port i 0
  let b := g.port i 1
  let c := g.port (g.m+i) 0
  let d := g.port (g.m+i) 1
  [(d,a),(b,c),(c,d),(a,b)]
def target3 (g : Layout) := (List.range g.count).flatMap g.line ++ (g.last ++ g.last.map (g.n+·)) ++
  (List.range g.count).flatMap g.atPort ++ (List.range g.count).flatMap g.atMiddle
def moves3 (g : Layout) :=
  (List.range g.count).flatMap g.layer3 ++ (List.range g.m).flatMap g.ring4

theorem sizes (g : Layout) : g.target3.length=8*g.n*g.m + 2*g.n + 4*g.m ∧
    g.moves3.length=8*g.n*g.m+10*g.m := by
  simp [target3,moves3,layer3,line,first,second,last,atPort,atMiddle,ring4,List.length_flatMap,wide,count]
  constructor <;> ring
end OrderedSwaps.Cost.Layout

namespace OrderedSwaps.Words
open OrderedSwaps.Network OrderedSwaps.Cost OMA.S_mo_464686

variable {m n : ℕ}
def address (m n : ℕ) : Cell m n ≃ Fin (size m n + m*n) :=
  (Equiv.sumCongr (number m n) finProdFinEquiv).trans finSumFinEquiv
theorem enum3 {A : Type} (f : Cell m n → A) :
    List.ofFn (f ∘ (address m n).symm) =
    List.ofFn ((f ∘ Sum.inl) ∘ (number m n).symm) ++
    (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => f (mid i j))) := by
  rw [List.ofFn_add,enumerated_grid (m:=m) (n:=n)]
  have left (i : Fin (size m n)) :
      (address m n).symm (Fin.castLE (Nat.le_add_right _ _) i) = Sum.inl ((number m n).symm i) := by
    apply (address m n).injective
    simp only [Equiv.apply_symm_apply]
    change _ = Fin.castAdd _ (number m n ((number m n).symm i))
    rw [Equiv.apply_symm_apply]
    rfl
  have right (i : Fin m) (j : Fin n) :
      (address m n).symm (Fin.natAdd (size m n) (finProdFinEquiv (i,j))) = mid i j :=
    (address m n).symm_apply_apply (mid i j)
  simp only [Function.comp_apply,left,right]
  rfl

abbrev G3 (s : Input) := s.board.twins
abbrev num (s : Input) := address (K s) (W s)
abbrev finish3 (s : Input) := expand3 ((G3 s).crossGoal (samePermutation s.tgt))
abbrev plan (s : Input) := fromLists s.target s.moves

theorem yr (s : Input) (k : Fin (K s+1)) (j : Fin (W s)) :
    (num s (Sum.inl (reg k j))).val=(plan s).pos k.val j.val := reg_pos s k j
theorem yc (s : Input) (i : Fin (K s)) (b : Bool) :
    (num s (Sum.inl (clean i b))).val=(plan s).port i.val b.toNat := clean_port s i b
theorem ym (s : Input) (i : Fin (K s)) (j : Fin (W s)) :
    (num s (mid i j)).val=(plan s).middle i.val j.val := by
  change size (K s) (W s)+(j.val+W s*i.val) =
    W s*(K s+1)+0+2*K s+0+(W s*i.val+j.val)
  unfold size
  ring

theorem plan_at (s : Input) (i : Fin (K s)) :
    (plan s).pin i.val=(((G3 s).a i).val,((G3 s).b i).val) := by
  rw [plan,Layout.pin_eq]
  exact p_at s i

theorem other_at (s : Input) (i : Fin (K s)) : (plan s).other i.val=(mate i).val := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (half s.moves.length).surjective i
  change (plan s).other (copy b j).val=(mate (copy b j)).val
  rw [mate_copy]
  cases b <;> simp [Layout.other,plan,fromLists,add_comm]

end OrderedSwaps.Words
