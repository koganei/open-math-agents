import Mathlib
import OMAStatements.S_mo_464686
namespace OrderedSwaps.Frames
open OMA.S_mo_464686

def complete (w : Word) (j : ℕ) := (List.range (j+1)).all (fun i => w.getD (2*i) false)
def width (w : Word) := ((List.range w.length).filter (complete w)).length
def first (w : Word) := (List.range (width w)).map (fun i => w.getD (2*i+1) false)
def rest (w : Word) := w.drop (2*width w+1)

theorem bodyLen (w : Word) : (delimit w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (delimit w).length+1+1=2*(w.length+1)+1
    omega

theorem flag (w r : Word) (j : ℕ) (h : j ≤ w.length) :
    (delimit w++r).getD (2*j) false = decide (j<w.length) := by
  induction w generalizing j with
  | nil =>
    obtain rfl : j=0 := by simpa using h
    rfl
  | cons b w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)=2*j+2 by omega]
      change (delimit w++r).getD (2*j) false=decide (j+1<w.length+1)
      simpa using ih j (by simpa using h)

theorem value (w r : Word) (j : ℕ) (h : j < w.length) :
    (delimit w++r).getD (2*j+1) false=w.getD j false := by
  induction w generalizing j with
  | nil => simp at h
  | cons b w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega]
      exact ih j (by simpa using h)

theorem complete_correct (w r : Word) (j : ℕ) : complete (delimit w++r) j=decide (j<w.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [complete,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    by_contra hn
    have z := h w.length (by omega)
    rw [flag w r w.length le_rfl] at z
    simp at z
  · intro h i hi
    rw [flag w r i (by omega)]
    exact decide_eq_true (by omega)

theorem count_initial (n k : ℕ) (le : k≤n) :
    ((List.range n).filter (fun i => decide (i<k))).length=k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    rfl
  | succ n ih =>
    by_cases p:k≤n
    · simp [List.range_succ,show ¬n<k by omega,ih k p]
    · obtain rfl : k=n+1 := by omega
      rw [List.filter_eq_self.mpr (by intro i hi; simpa using List.mem_range.mp hi),List.length_range]

@[simp] theorem width_correct (w r : Word) : width (delimit w++r)=w.length := by
  unfold width
  rw [show complete (delimit w++r)=(fun j => decide (j<w.length)) from funext (complete_correct w r)]
  apply count_initial
  rw [List.length_append,bodyLen]; omega

@[simp] theorem first_correct (w r : Word) : first (delimit w++r)=w := by
  apply List.ext_getElem
  · simp [first]
  · intro j h _
    simp only [first,width_correct,List.getElem_map,List.getElem_range]
    rw [value w r j (by simpa [first] using h),List.getD_eq_getElem?_getD]
    simp_all

@[simp] theorem rest_correct (w r : Word) : rest (delimit w++r)=r := by
  simp only [rest,width_correct,←bodyLen w,List.drop_left]

def after (w : Word) : ℕ → Word
  | 0 => w
  | j+1 => rest (after w j)

theorem after_shift (w : Word) (j : ℕ) : after w (j+1)=after (rest w) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg rest ih

theorem after_size (w : Word) (j : ℕ) : (after w j).length ≤ w.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((after w j).drop _).length≤w.length
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans ih

def records (ws : List Word) := ws.flatMap delimit

theorem after_records (ws : List Word) (j : ℕ) : after (records ws) j=records (ws.drop j) := by
  induction j generalizing ws with
  | zero => simp [after]
  | succ j ih =>
    rw [after_shift]
    cases ws with
    | nil => simpa [records,rest,after] using ih []
    | cons w ws =>
      change after (rest (delimit w++records ws)) j=records (ws.drop j)
      rw [rest_correct,ih]

def fields (w : Word) := ((List.range w.length).filter (fun j => !(after w j).isEmpty)).length
def field (w : Word) (j : ℕ) := first (after w j)

theorem records_empty (ws : List Word) : (records ws).isEmpty=ws.isEmpty := by
  cases ws with
  | nil => rfl
  | cons w ws => cases w <;> rfl

theorem records_size (ws : List Word) : ws.length≤(records ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ws.length+1≤(delimit w++records ws).length
    rw [List.length_append,bodyLen]; omega

@[simp] theorem fields_correct (ws : List Word) : fields (records ws)=ws.length := by
  unfold fields
  simp only [after_records,records_empty]
  have f : (fun j => !(ws.drop j).isEmpty) = (fun j => decide (j<ws.length)) := by
    funext j
    cases h:ws.drop j with
    | nil =>
      have eq := congrArg List.length h
      simp only [List.length_drop,List.length_nil] at eq
      simp [show ¬j<ws.length by omega]
    | cons a l =>
      have eq := congrArg List.length h
      simp only [List.length_drop,List.length_cons] at eq
      simp [show j<ws.length by omega]
  rw [f]
  exact count_initial _ _ (records_size ws)

@[simp] theorem field_correct (ws : List Word) (j : ℕ) :
    field (records ws) j=ws[j]?.getD [] := by
  rw [field,after_records]
  cases h:ws.drop j with
  | nil =>
    have h' := congrArg List.head? h
    change []=ws[j]?.getD []
    simpa [List.head?_drop] using congrArg (fun v : Option Word => v.getD []) h'
  | cons w rest =>
    have h' := congrArg List.head? h
    rw [show records (w::rest)=delimit w++records rest from rfl,first_correct]
    simpa [List.head?_drop] using congrArg (fun v : Option Word => v.getD []) h'.symm

end OrderedSwaps.Frames

