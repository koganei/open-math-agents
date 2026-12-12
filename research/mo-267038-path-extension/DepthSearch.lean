import IterPoly
import GraphLayer
import VerifierFacts
namespace PathExtension.DepthSearch
open Turing BoundedRows WordOps UnaryOps GraphLayer
open ThreeCNF.SharedNAE (uniform thenWord)

noncomputable def repeatState {D S X A : Type} [Fintype X] [Fintype A] [Inhabited A] {e : D → List X} {enc : S → List A}
    {s : D → S} {n : D → ℕ} {f : S → S} (S₁ : TM2ComputableInPolyTime e enc s) (N : Unary e n)
    (step : TM2ComputableInPolyTime enc enc f) (small : ∀ z,(enc (f z)).length≤(enc z).length) :
    TM2ComputableInPolyTime e enc (fun d => f^[n d] (s d)) := by
  let rawState : TM2ComputableInPolyTime e id (fun d => enc (s d)) := {S₁ with outputsFun := S₁.outputsFun}
  let word := thenWord rawState (mapLetters (@some A))
  let delims := thenWord (raw N) (mapLetters (fun _ : Unit => (none : Option A)))
  let both := uniform (append word delims) (g:=fun d => IterMachine.coding enc (s d,n d)) (fun d => by
    simp [IterMachine.coding,IterMachine.packed,ticks])
  let call : TM2ComputableInPolyTime e (IterMachine.coding enc) (fun d => (s d,n d)) := {both with outputsFun := both.outputsFun}
  let outer := IterMachine.compiler step small
  exact RectGrid.compose (f:=fun d => (s d,n d)) (h:=fun z => f^[z.2] z.1) call outer

def layer {D : Type} (G : Network D) (d : D) : ℕ → Fin (G.n d) → Bool
  | 0,i => decide (i.val=G.target d)
  | k+1,i => layer G d k i || (List.finRange (G.n d)).any (fun j => layer G d k j && G.edge d i.val j.val)

theorem iterated {D : Type} (G : Network D) (d : D) (k : ℕ) :
    (next G)^[k] (initial G d)=⟨d,layer G d k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

def fullBits {D : Type} (G : Network D) (d : D) := (List.finRange (G.n d)).map (layer G d (G.n d))

noncomputable def search {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime e id (fullBits G) := by
  letI : Inhabited (X ⊕ Bool) := ⟨Sum.inr false⟩
  let M := repeatState (initialCode C) C.order (nextCode C) (fun s => (fixed_space G e s).le)
  let word := RectGrid.compose M (values G e)
  refine uniform word (fun d => ?_)
  rw [iterated]
  rfl

theorem layer_ball {D : Type} (N : Network D) (d : D) (G : SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
    (t : Fin (N.n d)) (ht : N.target d=t.val) (adj : ∀ i j : Fin (N.n d),N.edge d i.val j.val=true ↔ G.Adj i j)
    (k : ℕ) (i : Fin (N.n d)) : layer N d k i=true ↔ i∈PathTranscript.ball G t k := by
  induction k generalizing i with
  | zero => simp [layer,PathTranscript.ball,ht,Fin.ext_iff]
  | succ k ih =>
    simp [layer,PathTranscript.ball,List.any_eq_true,ih,adj]

theorem search_reaches {D : Type} (N : Network D) (d : D) (G : SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
    (s t : Fin (N.n d)) (ht : N.target d=t.val) (adj : ∀ i j : Fin (N.n d),N.edge d i.val j.val=true ↔ G.Adj i j) :
    WordArrays.bit (fullBits N d) s.val=true ↔ G.Reachable s t := by
  have atIndex : WordArrays.bit (fullBits N d) s.val=layer N d (N.n d) s := by
    simp [WordArrays.bit,fullBits]
  rw [atIndex]
  exact (layer_ball N d G t ht adj _ s).trans (PathTranscript.ball_reachable G t s)

end PathExtension.DepthSearch

