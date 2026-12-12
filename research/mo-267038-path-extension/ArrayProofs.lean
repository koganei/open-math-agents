import WordArrays
namespace PathExtension.WordArrays
open OMA.S_mo_267038 (encode)
open ThreeCNF.SharedNAE (uniform)

theorem read_block {A X : Type} (xs : List A) (code : A → List X) (n : ℕ) (len : ∀ a,(code a).length=n)
    (i : Fin xs.length) (j : Fin n) : (xs.flatMap code)[i.val*n+j.val]?=(code (xs.get i))[j.val]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · change (code a++xs.flatMap code)[0*n+j.val]?=_
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [len]; exact j.isLt)]
      rfl
    · change (code a++xs.flatMap code)[(k.val+1)*n+j.val]?=_
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),len]
      rw [show k.val*n+n+j.val-n=k.val*n+j.val by omega]
      exact ih k

theorem header_size (n : ℕ) (tail : List Bool) : dimension (List.replicate n true++false::tail)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change dimension (List.replicate n true++false::tail)+1=_
    rw [ih]

theorem dimension_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    dimension (encode G xs)=n := by rw [dissect]; exact header_size n _

theorem requests_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    requests (encode G xs) n=xs.length := by
  rw [requests,code_length]
  change ((n+1+n*n+xs.length*(4*n))-(n+1+n*n))/(4*n)=_
  rw [Nat.add_sub_cancel_left]
  cases n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs => exact Fin.elim0 (a 0)
  | succ n => exact Nat.mul_div_cancel _ (by omega)

theorem skip_prefix {A : Type} (s t : List A) (j : ℕ) :
    (s++t)[s.length+j]?=t[j]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem matrix_array {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (matrix G)[u.val*n+v.val]?=some (decide (G.Adj u v)) := by
  classical
  let f (i : Fin n) := (List.finRange n).map fun j => decide (G.Adj i j)
  let a : Fin (List.finRange n).length := ⟨u.val,by simp⟩
  have ma : matrix G=(List.finRange n).flatMap f := by
    unfold matrix
    congr 1
    funext i
    unfold f
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp
  have eq : (List.finRange n).get a=u := by apply Fin.ext; simp [a]
  rw [ma,show u.val=a.val from rfl,read_block _ f n (by simp [f]) a v,eq]
  simp [f]

theorem matrix_encoded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs : List (Fin 4 → Fin n)) (u v : Fin n) :
    matrixBit (encode G xs) n u.val v.val=decide (G.Adj u v) := by
  rw [matrixBit,bit,dissect]
  let pre := List.replicate n true++[false]
  have h : pre.length=n+1 := by simp [pre]
  change (((List.replicate n true)++false::(_++_))[n+1+u.val*n+v.val]?).getD false=_
  rw [←List.singleton_append (x:=false),←List.append_assoc]
  change ((pre++(matrix G++xs.flatMap bitPath))[n+1+u.val*n+v.val]?).getD false=_
  rw [show n+1+u.val*n+v.val=pre.length+(u.val*n+v.val) by omega,skip_prefix]
  have bound : u.val*n+v.val<(matrix G).length := by
    rw [matrix_length]
    have step := Nat.mul_le_mul_right n u.isLt
    rw [Nat.succ_mul] at step
    omega
  rw [List.getElem?_append_left bound,matrix_array]
  rfl

theorem path_array {n : ℕ} (a : Fin 4 → Fin n) (j : Fin 4) (v : Fin n) :
    (bitPath a)[j.val*n+v.val]?=some (decide (v=a j)) := by
  let q : Fin (List.finRange 4).length := ⟨j.val,by simp⟩
  have r := read_block (List.finRange 4) (fun k => bitLabel (a k)) n (by simp [bitLabel]) q v
  have eq : (List.finRange 4).get q=j := by apply Fin.ext; simp [q]
  rw [eq] at r
  change (bitPath a)[j.val*n+v.val]?=_ at r
  rw [r]; simp [bitLabel]

theorem label_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) (p : Fin xs.length) (j : Fin 4) (v : Fin n) :
    labelBit (encode G xs) n p.val j.val v.val=decide (v=xs.get p j) := by
  let pre := (List.replicate n true++[false])++matrix G
  have len : pre.length=base n := by simp [pre,base,matrix_length]; omega
  have word : encode G xs=pre++xs.flatMap bitPath := by rw [dissect]; simp [pre,List.append_assoc]
  rw [labelBit,bit,word]
  have pos : labelPos n p.val j.val v.val=pre.length+(p.val*(4*n)+(j.val*n+v.val)) := by rw [len,labelPos]; ring
  rw [pos,skip_prefix]
  have hv : j.val*n+v.val<4*n := by
    have h := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at h
    omega
  rw [read_block xs bitPath (4*n) path_size p ⟨_,hv⟩,path_array]
  rfl

theorem choose_index {p : ℕ → Bool} {n : ℕ} (i : Fin n) (unique : ∀ j : Fin n,p j.val=decide (j=i)) :
    RankSelect.nth p n 0=i.val := by
  have yes : p i.val=true := by simp [unique i]
  have before : (List.range i.val).filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have lt := List.mem_range.mp hj
    let q : Fin n := ⟨j,lt_trans lt i.isLt⟩
    have diff : q≠i := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
    simpa [q,diff] using unique q
  have rank : RankSelect.count p i.val=0 := by simp [RankSelect.count,RankSelect.indices,before]
  have h := RankSelect.rank_hit i.isLt yes
  rw [rank] at h
  simp [RankSelect.nth,h]

theorem chosen_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) (p : Fin xs.length) (j : Fin 4) :
    chosen (encode G xs) n p.val j.val=(xs.get p j).val :=
  choose_index _ (label_encoded G xs p j)

end PathExtension.WordArrays

