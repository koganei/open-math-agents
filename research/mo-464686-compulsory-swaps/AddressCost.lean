import Layout
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686 P156 OrderedSwaps.Frames
open PaperLib.Computability (polyTime_list_append)

variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {i j : D → ℕ}
theorem wideM (W : Bin e w) : U e (fun d => (layout (w d)).wide) := qadd (wiresM W) (wiresM W)
theorem countM (W : Bin e w) : U e (fun d => (layout (w d)).count) := qadd (stagesM W) (stagesM W)

theorem posM (W : Bin e w) (I : U e i) (J : U e j) : U e (fun d => (layout (w d)).pos (i d) (j d)) :=
  qadd (qmul (wideM W) I) J
theorem portM (W : Bin e w) (I : U e i) (b : ℕ) : U e (fun d => (layout (w d)).port (i d) b) :=
  qadd (qadd (posM W (qadd (countM W) (qconst 1)) (qconst 0)) (qmul (qconst 2) I)) (qconst b)

def project (side : Bool) (p : ℕ × ℕ) := if side then p.2 else p.1
theorem pinM (W : Bin e w) (I : U e i) (side : Bool) :
    U e (fun d => project side ((layout (w d)).pin (i d))) := by
  let pin1 := endpointM W I (qconst side.toNat)
  let pin2 := endpointM W (qsub I (stagesM W)) (qconst side.toNat)
  let M := (qlt I (stagesM W)).ite pin1 ((qlt I (countM W)).ite (qadd (wiresM W) pin2) (qconst 0))
  apply M.of_eq
  intro d
  by_cases h:i d<stages (w d)
  · cases side <;> simp [h,Layout.pin,layout,project]
  by_cases h₂:i d<stages (w d)+stages (w d)
  · cases side <;> simp [h,h₂,Layout.pin,Layout.count,layout,project]
  · cases side <;> simp [h,h₂,Layout.pin,Layout.count,layout,project]

theorem oldM (W : Bin e w) (I : U e i) (J : U e j) : U e (fun d => (layout (w d)).oldAt (i d) (j d)) := by
  apply ((qeq J (pinM W I false)).ite (portM W I 0)
    ((qeq J (pinM W I true)).ite (portM W I 1) (posM W (qadd I (qconst 1)) J))).of_eq
  intro d
  simp [Layout.oldAt,project]

theorem indexM {v : D → ℕ} (V : U e v) : Bin e (fun d => OMA.S_mo_464686.encodeIndex (v d)) :=
  putDelimit (binary V)

def encPair (p : ℕ × ℕ) := OMA.S_mo_464686.encodeIndex p.1 ++ OMA.S_mo_464686.encodeIndex p.2
theorem pairM {a b : D → ℕ} (h₁ : U e a) (h₂ : U e b) : Bin e (fun d => encPair (a d,b d)) :=
  polyTime_list_append (indexM h₁) (indexM h₂)

end OrderedSwaps.Cost

