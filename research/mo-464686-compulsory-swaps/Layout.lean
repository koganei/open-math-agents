import WriterSpec
namespace OrderedSwaps.Cost
open OMA.S_mo_464686

structure Layout where
  n : ℕ
  m : ℕ
  target : ℕ → ℕ
  pair : ℕ → ℕ × ℕ

def layout (w : Word) : Layout :=
  ⟨wires w,stages w,label w,fun i => (endpoint w i 0,endpoint w i 1)⟩
def fromLists (t : List ℕ) (ps : List (ℕ × ℕ)) : Layout :=
  ⟨t.length,ps.length,fun i => t[i]?.getD 0,fun i => ps[i]?.getD (0,0)⟩

theorem layout_eq (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps) :
    layout (encodeInstance t ps)=fromLists t ps := by
  unfold layout fromLists
  rw [wires_eq,stages_eq,show label (encodeInstance t ps)=(fun i => t[i]?.getD 0) from funext (labels_eq t ps valid)]
  rw [show (fun i => (endpoint (encodeInstance t ps) i 0,endpoint (encodeInstance t ps) i 1))=
    (fun i => ps[i]?.getD (0,0)) from funext (endpoints_eq t ps valid)]

namespace Layout
def wide (g : Layout) := g.n+g.n
def count (g : Layout) := g.m+g.m
def pos (g : Layout) (i j : ℕ) := g.wide*i+j
def port (g : Layout) (i b : ℕ) := g.pos (g.count+1) 0+2*i+b
def pin (g : Layout) (i : ℕ) : ℕ × ℕ :=
  if i<g.m then g.pair i else if i<g.count then
    (g.n+(g.pair (i-g.m)).1,g.n+(g.pair (i-g.m)).2) else (0,0)
def oldAt (g : Layout) (i j : ℕ) :=
  if j=(g.pin i).1 then g.port i 0 else if j=(g.pin i).2 then g.port i 1 else g.pos (i+1) j
def a (g : Layout) (i : ℕ) := g.pos i (g.pin i).1
def b (g : Layout) (i : ℕ) := g.pos i (g.pin i).2
def regular (g : Layout) (i : ℕ) := (List.range g.wide).map (fun j => g.oldAt i j)
def last (g : Layout) := (List.range g.n).map g.target
def parked (g : Layout) (i : ℕ) := [g.pos (i+1) (g.pin i).1,g.pos (i+1) (g.pin i).2]
def row (g : Layout) (i : ℕ) :=
  (List.range g.wide).map (fun j => (g.pos i j,g.pos (i+1) j)) ++
    [(g.a i,g.b i),(g.a i,g.port i 0),(g.b i,g.port i 1)]
def clean (g : Layout) (i : ℕ) :=
  let x := g.port i 0
  let c := (x,g.port (g.m+i) 0)
  let b := (x,g.port i 1)
  let d := (x,g.port (g.m+i) 1)
  [c,c,b,b,d,d]
def targetList (g : Layout) :=
  (List.range g.count).flatMap (fun i => g.regular i) ++ (g.last ++ g.last.map (g.n+·)) ++
    (List.range g.count).flatMap (fun i => g.parked i)
def swapList (g : Layout) := (List.range g.count).flatMap (fun i => g.row i) ++ (List.range g.m).flatMap (fun i => g.clean i)

theorem pin_eq (t : List ℕ) (ps : List (ℕ × ℕ)) (i : ℕ) :
    (fromLists t ps).pin i=(ps++ps.map (fun p => (t.length+p.1,t.length+p.2)))[i]?.getD (0,0) := by
  change (if i<ps.length then ps[i]?.getD (0,0) else if i<ps.length+ps.length then
    (t.length+(ps[i-ps.length]?.getD (0,0)).1,t.length+(ps[i-ps.length]?.getD (0,0)).2) else (0,0)) = _
  by_cases h:i<ps.length
  · simp [h,List.getElem?_append_left h]
  rw [if_neg h,List.getElem?_append_right (Nat.le_of_not_gt h),List.getElem?_map]
  by_cases h₂:i<ps.length+ps.length
  · have hj:i-ps.length<ps.length := by omega
    simp [h₂,hj]
  · have hj:ps.length ≤ i-ps.length := by omega
    simp [h₂,List.getElem?_eq_none hj]

theorem last_eq (t : List ℕ) (ps : List (ℕ × ℕ)) : (fromLists t ps).last=t := by
  apply List.ext_getElem
  · simp [last,fromLists]
  · intro j _ hj
    simp [last,fromLists,hj]

theorem asExpected (t : List ℕ) (ps : List (ℕ × ℕ)) :
    ((fromLists t ps).targetList,(fromLists t ps).swapList)=expected t ps := by
  simp only [targetList,swapList,regular,oldAt,parked,row,clean,a,b,last_eq,pin_eq]
  rfl

end Layout
end OrderedSwaps.Cost

