import PrivateCost
import ThreeConclusion

namespace OrderedSwaps.Private
open OrderedSwaps.Network OrderedSwaps.Words OrderedSwaps.Cost OMA.S_mo_464686
variable {m n u : ℕ}

def shade (c : Fin n → Bool) (j : Fin (n+n)) := c ((half n).symm j).2

theorem shade_wire (G : Board m n u) (c : Fin n → Bool) (s b : Bool) (i : Fin m) :
    shade c (G.twins.wire (copy s i) b) = c (G.wire i b) := by
  change shade c (G.doubled.wire (copy s i) b)=_
  cases b <;> simp [Board.wire,Board.doubled,shade,copy,pairedWire]

def paint3 (G : Board m n u) (c : Fin n → Bool) : Cell (m+m) (n+n) → Bool
  | .inl (.inl (_,j)) => shade c j
  | .inl (.inr (i,b)) => !(shade c (G.twins.wire i b))
  | .inr (_,j) => !(shade c j)

theorem cycle_sides (j : Fin 4) : (cycleAt j).1.2 ≠ (cycleAt j).2.2 := by decide +revert

theorem colored (G : Board m n u) (c : Fin n → Bool) (diff : ∀ i,c (G.a i)≠c (G.b i))
    (j : Index3 (m+m) (n+n) (m*4)) :
    paint3 G c (G.twins.edge3 j).1 ≠ paint3 G c (G.twins.edge3 j).2 := by
  have inject (i : Fin m) : Function.Injective (fun b => c (G.wire i b)) := by
    rintro (_|_) (_|_) <;> simp [Board.wire,diff i,Ne.symm (diff i)]
  rcases j with ⟨i,j⟩|⟨i,j⟩|i|⟨i,b⟩|j
  · simp [Board.edge3,paint3,top,up,reg,mid]
  · simp [Board.edge3,paint3,bot,down,reg,mid]
  · obtain ⟨⟨s,i⟩,rfl⟩ := (half m).surjective i
    change (!(shade c (G.twins.wire (copy s i) false))) ≠ (!(shade c (G.twins.wire (copy s i) true)))
    rw [shade_wire,shade_wire]
    simpa [Board.wire] using diff i
  · simp [Board.edge3,paint3,top,up,reg,port3,clean]
  · obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m:=m) (n:=4)).surjective j
    simp only [Board.edge3,Board.twins,cyclePair,Equiv.symm_apply_apply,pairClean,paint3]
    change (!(shade c (G.twins.wire (copy (cycleAt k).1.1 i) (cycleAt k).1.2))) ≠
      (!(shade c (G.twins.wire (copy (cycleAt k).2.1 i) (cycleAt k).2.2)))
    rw [shade_wire,shade_wire]
    simpa using (inject i).ne (cycle_sides k)

theorem board_bi (G : Board m n u) (c : Fin n → Bool) (diff : ∀ i,c (G.a i)≠c (G.b i))
    {k : ℕ} (e : Cell (m+m) (n+n) ≃ Fin k) :
    Bi (G.twins.raw3.map (pairCode e)) := by
  let paint := fun x : ℕ => if h:x<k then paint3 G c (e.symm ⟨x,h⟩) else false
  have on (x) : paint (e x).val=paint3 G c x := by simp [paint]
  refine ⟨paint,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have inv : G.twins.raw3.Perm (inventory G.twins.edge3) := inventory3 G.twins (fun _ => false)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (inv.mem_iff.mp hq)
  simp only [pairCode,Function.comp_apply,on]
  exact colored G c diff _

theorem output_bi (s : Input) (bi : Bi s.moves) : Bi (plan s).moves3 := by
  obtain ⟨c,h⟩ := bi
  rw [←moves3_eq]
  exact board_bi s.board (fun j => c j.val) (fun i => h _ (List.get_mem s.moves i)) _

theorem hard (L : Language) (h : InNP L) :
    ∃ f : Word → Word, PolyTime id id f ∧
      ∀ x, ∃ t ps, f x=encodeInstance t ps ∧ WellFormed t ps ∧ Sparse t.length ps ∧ Bi ps ∧
        (L x ↔ swapLanguage (f x)) := by
  obtain ⟨g,⟨M,_⟩,source⟩ := bipartite_source L h
  obtain ⟨R⟩ := write3M (e:=id) (w:=g) ⟨M⟩
  refine ⟨write3 ∘ g,TM2Fin.finitize R,?_⟩
  intro x
  obtain ⟨t,ps,eq,valid,bi,reach⟩ := source x
  let s : Input := ⟨t,ps,valid.1,fun p hp => ⟨(valid.2 p hp).1,(valid.2 p hp).2,ne_of_bi bi p hp⟩⟩
  have encoded : (write3 ∘ g) x=encodeInstance (plan s).target3 (plan s).moves3 := by
    rw [Function.comp_apply,eq,write3,layout_eq t ps valid]
  have ok := written_sparse s
  refine ⟨_,_,encoded,ok.1,ok.2,output_bi s bi,?_⟩
  rw [encoded]
  exact reach.trans (correct3 s)

end OrderedSwaps.Private
