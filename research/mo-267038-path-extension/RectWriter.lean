import RectGrid
namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open ThreeCNF.SharedNAE (uniform thenWord substitute)

/-- Serialize the square indexed by the first dimension. Completion produces
a square, so its row and column dimensions agree definitionally. -/
def asData {D : Type} (g : Grid D) (d : D) : BoardAccess.Data :=
  ⟨g.height d,fun e => g.cell d e.1.val e.2.val⟩

def tableTokens {D : Type} (g : Grid D) (d : D) :=
  let n := g.height d
  (List.finRange (n*n)).flatMap fun k => symbolBits (g.cell d (k.val/n) (k.val%n))

theorem asData_word {D : Type} (g : Grid D) (d : D) :
    BoardAccess.input (asData g d)=List.replicate (g.height d) true++[false]++tableTokens g d := by
  unfold BoardAccess.input sourceWord pairs tableTokens
  rw [List.flatMap_map,List.append_assoc]
  rfl

noncomputable def serialize {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e BoardAccess.input (asData g) := by
  let b := fun d => g.height d*g.height d
  let B := mul G.height G.height
  let s := outer e b
  let h := lift b G.height
  let k := counter e b
  let cell := G.cell s (div k h) (mod k h)
  let codes := thenWord cell (substitute symbolBits)
  let body := uniform codes (g:=fun q : Ix b => symbolBits (g.cell q.1 (q.2.val/g.height q.1) (q.2.val%g.height q.1)))
    (fun q => by change symbolBits _++[]=symbolBits _; rw [List.append_nil])
  let data : TM2ComputableInPolyTime e id (tableTokens g) := loop B body
  let ones := uniform (thenWord (raw G.height) (mapLetters (fun _ : Unit => true)))
    (g:=fun d => List.replicate (g.height d) true) (fun d => by change (List.replicate _ ()).map _=_; simp)
  let M := uniform (append (append ones (constant e [false])) data) (g:=fun d => BoardAccess.input (asData g d))
    (fun d => (asData_word g d).symm)
  exact {M with outputsFun := M.outputsFun}

noncomputable def completionMachine {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e BoardAccess.input (asData (completed g)) := serialize (growCode (growCode (growCode G)))

def path {D : Type} (g : Grid D) (d : D) := compileTable (asData (completed g) d).table

noncomputable def graphMachine {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e id (path g) := BoardAccess.afterTable (completionMachine G)

theorem path_agrees {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    path g d=reduceWord (Completion.cubeWord (g.table d)) := by
  have eq : (asData (completed g) d).table=Completion.cells (Completion.number (g.table d)) := by
    funext q
    exact congrFun (congrFun (completed_table g d) q.1) q.2
  rw [path,eq,Completion.cubeWord,reduce_table _ (Completion.registered_cubic _ (Completion.number_cubic _ ok))]
  rfl

theorem path_correct {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    OMA.S_mo_267038.Recognition (path g d) ↔ Completion.feasible (g.table d) := by
  rw [path_agrees g d ok]
  exact Completion.target_iff _ ok

theorem path_promised {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    promised (path g d) := by
  rw [path_agrees g d ok]; exact Completion.target_promised _

end PathExtension.RectGrid

