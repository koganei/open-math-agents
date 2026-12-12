import GridPorts
namespace OrderedSwaps.Table
open OMA.S_mo_464686

def stubs (w : Word) := dimension w*dimension w
def rowId (w : Word) (x : ℕ) := x/dimension w
def colId (w : Word) (x : ℕ) := x%dimension w
def liveAt (w : Word) (x : ℕ) := value w (rowId w x) (colId w x) 0
def freeAt (w : Word) (x : ℕ) := liveAt w x && decide (pinNumber w (rowId w x) (colId w x)=0)
def location (w : Word) (left : Bool) (i c : ℕ) := coord (dimension w) (choice w left i) c
def finalColor (w : Word) (x : ℕ) :=
  let a := rowId w x
  let b := colId w x
  if a=location w false b 0 then 0 else if a=location w false b 1 then 1 else 2
def targetAt (w : Word) (x : ℕ) := if liveAt w x then
  colId w x * dimension w + location w true (colId w x) (finalColor w x) else x

def classAt (w : Word) (phase x : ℕ) :=
  if phase=0 then (if freeAt w x then rowId w x else dimension w+x)
  else if phase=1 then (if liveAt w x then colId w x else dimension w+x)
  else finalColor w x

def band (w : Word) (phase : ℕ) :=
  (List.range (stubs w)).flatMap fun x => ((List.range (stubs w)).filter
    (fun y => decide (x≠y ∧ classAt w phase x=classAt w phase y))).map (fun y => (x,y))

def output (w : Word) := if allRows w then
  ((List.range (stubs w)).map (targetAt w),(band w 0++band w 1)++band w 2)
  else ([1,0],[])
def write (w : Word) := encodeInstance (output w).1 (output w).2

theorem coord_row {n} (T : Grid n) (x : Wire n) : rowId (encode n T) (finProdFinEquiv x).val=x.1.val := by
  rw [rowId,dimension_eq]
  change (x.2.val+n*x.1.val)/n=_
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.2.isLt),Nat.div_eq_of_lt x.2.isLt,Nat.zero_add]
theorem coord_col {n} (T : Grid n) (x : Wire n) : colId (encode n T) (finProdFinEquiv x).val=x.2.val := by
  rw [colId,dimension_eq]
  change (x.2.val+n*x.1.val)%n=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.isLt]

theorem loc_eq {n} (T : Grid n) (good : allRows (encode n T)=true) (left : Bool) (i : Fin n) (c : Fin 3) :
    location (encode n T) left i.val c.val=(chosen T good left i c).val := by
  rw [location,dimension_eq]
  exact coord_eq ⟨_,index_ok T good left i⟩ c

theorem color_at {n} (T : Grid n) (reg : cubic T) (good : allRows (encode n T)=true) (x : Wire n) :
    finalColor (encode n T) (finProdFinEquiv x).val=((family T reg good false).color x).val := by
  rw [finalColor,coord_row,coord_col,show location (encode n T) false x.2.val 0=_ from loc_eq T good false x.2 0,
    show location (encode n T) false x.2.val 1=_ from loc_eq T good false x.2 1]
  change _=(colorOf (chosen T good false x.2) x.1).val
  let g := chosen T good false x.2
  change (if x.1.val=(g 0).val then 0 else if x.1.val=(g 1).val then 1 else 2)=(colorOf g x.1).val
  by_cases h:x.1=g 0
  · rw [if_pos (congrArg Fin.val h),colorOf,if_pos h]; rfl
  rw [if_neg (fun eq => h (Fin.ext eq)),colorOf,if_neg h]
  by_cases j:x.1=g 1
  · rw [if_pos (congrArg Fin.val j),if_pos j]; rfl
  · rw [if_neg (fun eq => j (Fin.ext eq)),if_neg j]; rfl

theorem live_at {n} (T : Grid n) (x : Wire n) :
    liveAt (encode n T) (finProdFinEquiv x).val=occupied T x := by
  rw [liveAt,coord_row,coord_col,live_eq]
  rfl

theorem free_at {n} (T : Grid n) (x : Wire n) :
    freeAt (encode n T) (finProdFinEquiv x).val=(occupied T x && (pins T x).isNone) := by
  rw [freeAt,live_at,coord_row,coord_col,pin_eq]
  unfold pins
  rcases T x.1 x.2 with _|(_|c) <;> simp [pinValue]

theorem target_at {n} (T : Grid n) (reg : cubic T) (good : allRows (encode n T)=true) (x : Wire n) :
    targetAt (encode n T) (finProdFinEquiv x).val=(finProdFinEquiv
      (OrderedSwaps.Ports.wirePerm (family T reg good true) (family T reg good false) (fun _ => Equiv.refl _) x)).val := by
  rw [targetAt,live_at,coord_col,dimension_eq,color_at T reg good,loc_eq T good]
  cases h : occupied T x with
  | false => simp [OrderedSwaps.Ports.wirePerm,OrderedSwaps.Ports.route,h]
  | true =>
    simp only [h,if_true,OrderedSwaps.Ports.wirePerm,Equiv.coe_fn_mk,OrderedSwaps.Ports.route,Equiv.refl_apply]
    let z := (chosen T good true x.2 ((family T reg good false).color x)).val
    change x.2.val*n+z=z+n*x.2.val
    ring

end OrderedSwaps.Table

