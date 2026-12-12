import RawSwitches
import Numbered
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Ports OrderedSwaps.Numbered OrderedSwaps.Blocks
def keyNumber {n : ℕ} : Fin n ⊕ Wire n → ℕ
  | .inl a => a.val
  | .inr x => n+(finProdFinEquiv x).val

theorem key_injective (n : ℕ) : Function.Injective (@keyNumber n) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Fin.ext h)
  · change a.val=n+_ at h; have := a.isLt; omega
  · change n+_=b.val at h; have := b.isLt; omega
  · exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h)))

theorem left_key {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) (x : Wire n) :
    classAt (encode n T) 0 (finProdFinEquiv x).val =
      keyNumber ((family T reg ok true).bucket (fun x => (pins T x).isNone) x) := by
  change (if freeAt (encode n T) _ then rowId (encode n T) _ else dimension (encode n T)+_) = _
  rw [free_at,coord_row,dimension_eq]
  cases h:(occupied T x && (pins T x).isNone) <;> simp [Family.bucket,groupKey,h,keyNumber,family,turn]

theorem right_key {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) (x : Wire n) :
    classAt (encode n T) 1 (finProdFinEquiv x).val =
      keyNumber ((family T reg ok false).bucket (fun _ => true) x) := by
  change (if liveAt (encode n T) _ then colId (encode n T) _ else dimension (encode n T)+_) = _
  rw [live_at,coord_col,dimension_eq]
  cases h:occupied T x <;> simp [Family.bucket,groupKey,h,keyNumber,family,turn]

theorem numeric_band {V G : Type} [DecidableEq V] [DecidableEq G] {N : ℕ} (e : V ≃ Fin N)
    (g : V → G) (k : ℕ → ℕ) (classes : ∀ x y,g x=g y ↔ k (e x).val=k (e y).val) :
    (network (all e) g (all e)).map (pairCode e)=
      (List.range N).flatMap (fun x => ((List.range N).filter (fun y => decide (x≠y ∧ k x=k y))).map ((x,·))) := by
  let num (x : V) := (e x).val
  have ne (x y : V) : x≠y ↔ num x≠num y :=
    ⟨fun h b => h (e.injective (Fin.ext b)),fun h b => h (congrArg num b)⟩
  have part (x : V) : (row (all e) g x).map (pairCode e)=
      (((all e).map num).filter (fun y => decide (num x≠y ∧ k (num x)=k y))).map ((num x,·)) := by
    simp only [row,List.map_map,List.filter_map,Function.comp_def]
    change ((all e).filter (fun y => decide (x≠y ∧ g x=g y))).map (fun y => (num x,num y))=_
    have cond : (fun y => decide (x≠y ∧ g x=g y))=(fun y => decide (num x≠num y ∧ k (num x)=k (num y))) := by
      funext y
      simp only [ne,classes,num]
    rw [cond]
  rw [←all_numbers e]
  simp only [network,List.map_flatMap,List.flatMap_map]
  exact List.flatMap_congr (fun x _ => part x)

theorem bands {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) :
    let e := @finProdFinEquiv n n
    let p := family T reg ok true
    let q := family T reg ok false
    (program (all e) (p.bucket fun x => (pins T x).isNone) (q.bucket fun _ => true) q.color).map (pairCode e) =
      (band (encode n T) 0++band (encode n T) 1)++band (encode n T) 2 := by
  let w := encode n T
  let e := @finProdFinEquiv n n
  let p := family T reg ok true
  let q := family T reg ok false
  have size : stubs w=n*n := by simp [stubs,w,dimension_eq]
  have L := numeric_band e (p.bucket (fun x => (pins T x).isNone)) (classAt w 0) (fun x y => by
    rw [left_key T reg ok,left_key T reg ok]; exact (key_injective n).eq_iff.symm)
  have R := numeric_band e (q.bucket (fun _ => true)) (classAt w 1) (fun x y => by
    rw [right_key T reg ok,right_key T reg ok]; exact (key_injective n).eq_iff.symm)
  have Z := numeric_band e q.color (classAt w 2) (fun x y => by
    change q.color x=q.color y ↔ finalColor w (e x).val=finalColor w (e y).val
    rw [color_at T reg ok,color_at T reg ok]
    exact Fin.ext_iff)
  unfold program band
  simp only [List.map_append]
  change (_++_)++_=_
  rw [L,R,Z,show stubs (encode n T)=n*n from size]
end OrderedSwaps.Table

