import OMAStatements.S_mo_331279

/- The finite midpoint inequality follows Halikias, Klartag and Slomka,
Discrete variants of Brunn–Minkowski type inequalities (2021), §2. The
Ferrers optimization, exchange rules and template application follow below. -/


namespace OMA.FerrersMidpoint

/-- Sum on a constant-sum diagonal, beginning at the smallest first coordinate. -/
def diagonal (f g : ℕ → ℕ) (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f u * g (v+n) + diagonal f g (u+1) v n

lemma peel_last (f g : ℕ → ℕ) (u v n : ℕ) :
    diagonal f g u v (n+1) = diagonal f g u (v+1) n + f (u+n) * g v := by
  induction n generalizing u v with
  | zero => simp [diagonal]
  | succ n ih =>
    simp only [diagonal] at *
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-- The elementary two-number comparison in Halikias–Klartag–Slomka, Fact 2.1. -/
lemma add_of_mul_max {a b c d : ℕ} (p : a*b ≤ c*d) (q : max a b ≤ max c d) :
    a+b ≤ c+d := by
  wlog hab : a ≤ b generalizing a b
  · rw [Nat.add_comm]
    apply this (by simpa [Nat.mul_comm] using p) (by simpa [max_comm] using q) (by omega)
  wlog hcd : c ≤ d generalizing c d
  · rw [Nat.add_comm c d]
    exact this (by simpa [Nat.mul_comm] using p) (by simpa [max_comm] using q) (by omega)
  rw [max_eq_right hab, max_eq_right hcd] at q
  by_contra! hh
  have hcb : c ≤ b := by omega
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le q
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hcb
  have ha : c+x+1 ≤ a := by omega
  have h := Nat.mul_le_mul_right b ha
  subst d
  nlinarith

lemma small_of_mul_max {a b c d : ℕ} (p : a*b ≤ c*d) (q : max c d ≤ max a b) :
    min a b ≤ min c d := by
  by_contra! hh
  have hp : (min c d) * (max c d) < (min a b) * (max a b) := by
    have ha : 0 < max a b := lt_of_lt_of_le (by omega : 0 < min a b) (min_le_max)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ q) (Nat.mul_lt_mul_of_pos_right hh ha)
  rw [min_mul_max,min_mul_max] at hp
  omega

/-- The one-dimensional midpoint inequality on each diagonal of two bounded sequences.
Its proof peels the extremal pair in the four-functions argument of Halikias, Klartag and Slomka. -/
lemma diagonal_midpoint (f g h k : ℕ → ℕ)
    (bound : ∀ i j, f i * g j ≤ h ((i+j)/2) * k ((i+j+1)/2)) (u v n : ℕ) :
    diagonal f g u v n ≤ diagonal h k ((u+v)/2) ((u+v+1)/2) n := by
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => simpa [diagonal] using bound u v
    | n+2 =>
      let l := (u+v)/2
      let r := (u+v+1)/2
      let A := f u * g (v+n+1)
      let B := f (u+n+1) * g v
      let C := h l * k (r+n+1)
      let D := h (l+n+1) * k r
      have cross : A*B ≤ C*D := by
        have hx := Nat.mul_le_mul (bound u v) (bound (u+n+1) (v+n+1))
        have h1 : (u+n+1+(v+n+1))/2 = l+n+1 := by dsimp [l]; omega
        have h2 : (u+n+1+(v+n+1)+1)/2 = r+n+1 := by dsimp [r]; omega
        rw [h1,h2] at hx
        dsimp [A,B,C,D,l,r]
        simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hx
      have both := ih n (by omega) (u+1) (v+1)
      have lhs := ih (n+1) (by omega) (u+1) v
      have rhs := ih (n+1) (by omega) u (v+1)
      have h1 : (u+1+(v+1))/2=l+1 := by dsimp [l]; omega
      have h2 : (u+1+(v+1)+1)/2=r+1 := by dsimp [r]; omega
      rw [h1,h2] at both
      have right : diagonal f g u v (n+2) = diagonal f g u (v+1) (n+1) + B := by
        simpa [B,Nat.add_assoc] using peel_last f g u v (n+1)
      have left : diagonal f g u v (n+2) = A + diagonal f g (u+1) v (n+1) := by
        simp [diagonal,A,Nat.add_assoc]
      have middle : diagonal f g u v (n+2) = A + diagonal f g (u+1) (v+1) n + B := by
        rw [left,peel_last]
        simp [B,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      have ri : diagonal h k l r (n+2) = diagonal h k l (r+1) (n+1) + D := by
        simpa [D,Nat.add_assoc] using peel_last h k l r (n+1)
      have le : diagonal h k l r (n+2) = C + diagonal h k (l+1) r (n+1) := by
        simp [diagonal,C,Nat.add_assoc]
      have mi : diagonal h k l r (n+2) = C + diagonal h k (l+1) (r+1) n + D := by
        rw [le,peel_last]
        simp [D,Nat.add_left_comm,Nat.add_comm]
      change diagonal f g u v (n+2) ≤ diagonal h k l r (n+2)
      by_cases cmp : max A B ≤ max C D
      · have := add_of_mul_max cross cmp
        omega
      have small := small_of_mul_max cross (le_of_not_ge cmp)
      have s : u+1+v = u+(v+1) := by omega
      rw [s] at lhs
      by_cases parity : (u+(v+1))/2=l
      · have other : (u+(v+1)+1)/2=r+1 := by dsimp [l,r] at *; omega
        rw [parity,other] at lhs rhs
        omega
      · have p1 : (u+(v+1))/2=l+1 := by dsimp [l] at *; omega
        have p2 : (u+(v+1)+1)/2=r := by dsimp [l,r] at *; omega
        rw [p1,p2] at lhs rhs
        omega

end OMA.FerrersMidpoint


namespace OMA.FerrersMidpoint
open Finset

lemma diagonal_eq (f g : ℕ → ℕ) (u v z : ℕ) :
    diagonal f g u v (z+1) =
      ∑ p ∈ HasAntidiagonal.antidiagonal z, f (u+p.1) * g (v+p.2) := by
  induction z generalizing u v with
  | zero => simp [diagonal]
  | succ z ih =>
    rw [diagonal,Finset.Nat.sum_antidiagonal_succ,ih]
    simp [Nat.add_left_comm,Nat.add_comm]

def clip (N : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i ≤ N then f i else 0

lemma square_sum (N : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ range (N+1), f i) * (∑ j ∈ range (N+1), g j) =
    ∑ z ∈ range (2*N+1), diagonal (clip N f) (clip N g) 0 0 (z+1) := by
  let s := (range (N+1)) ×ˢ (range (N+1))
  let w (p : ℕ × ℕ) := clip N f p.1 * clip N g p.2
  have hm : ∀ p ∈ s, p.1+p.2 ∈ range (2*N+1) := by
    intro p hp
    simp only [s,mem_product,mem_range] at hp
    simp only [mem_range]; omega
  calc
    _ = ∑ p ∈ s, w p := by
      rw [Finset.sum_mul_sum,Finset.sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp [w,clip,Nat.le_of_lt_succ (mem_range.mp hi),Nat.le_of_lt_succ (mem_range.mp hj)]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hm w]
      apply sum_congr rfl
      intro z _
      rw [diagonal_eq]
      simp only [Nat.zero_add]
      apply sum_subset (f:=w)
      · intro p hp
        exact HasAntidiagonal.mem_antidiagonal.mpr (mem_filter.mp hp).2
      · intro p hp hn
        have hz := HasAntidiagonal.mem_antidiagonal.mp hp
        have hs : p.1 > N ∨ p.2 > N := by
          by_contra! hc
          exact hn (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hz⟩)
        rcases hs with hs | hs <;> simp [w,clip,not_le.mpr hs]

/-- Finite integer-valued discrete Prékopa–Leindler inequality on an interval. -/
lemma four (N : ℕ) (f g h k : ℕ → ℕ)
    (hh : ∀ i ≤ N, ∀ j ≤ N, f i*g j ≤ h ((i+j)/2)*k ((i+j+1)/2)) :
    (∑ i ∈ range (N+1), f i) * (∑ j ∈ range (N+1), g j) ≤
      (∑ i ∈ range (N+1), h i) * (∑ j ∈ range (N+1), k j) := by
  rw [square_sum,square_sum]
  apply sum_le_sum
  intro z _
  apply diagonal_midpoint
  intro i j
  by_cases hi : i ≤ N <;> by_cases hj : j ≤ N
  · simpa [clip,hi,hj,show (i+j)/2 ≤ N by omega,show (i+j+1)/2 ≤ N by omega] using hh i hi j hj
  all_goals simp [clip, hi, hj]

def lo {a : ℕ} (i j : Idx a) : Idx a := ⟨(i.val+j.val)/2, by have := i.isLt; have := j.isLt; omega⟩
def hi {a : ℕ} (i j : Idx a) : Idx a := ⟨(i.val+j.val+1)/2, by have := i.isLt; have := j.isLt; omega⟩

lemma four_fin {a : ℕ} (f g h k : Idx a → ℕ)
    (hh : ∀ i j, f i*g j ≤ h (lo i j)*k (hi i j)) :
    (∑ i, f i) * (∑ j, g j) ≤ (∑ i, h i) * (∑ j, k j) := by
  let lift (w : Idx a → ℕ) := fun i : ℕ => if p : i < a+1 then w ⟨i,p⟩ else 0
  have eq (w : Idx a → ℕ) : ∑ i ∈ range (a+1), lift w i = ∑ j, w j := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [lift,dif_pos i.isLt]
  rw [←eq f,←eq g,←eq h,←eq k]
  apply four
  intro i hi' j hj
  have v := hh ⟨i,by omega⟩ ⟨j,by omega⟩
  simpa only [lift,lo,hi,dif_pos (show i < a+1 by omega),dif_pos (show j < a+1 by omega),
    dif_pos (show (i+j)/2<a+1 by omega),dif_pos (show (i+j+1)/2<a+1 by omega)] using v

lemma sum_cons {d a : ℕ} (f : Box (d+1) a → ℕ) :
    ∑ x, f x = ∑ t, ∑ y : Box d a, f (Fin.cons t y) := by
  rw [←Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv _).symm _ _ (fun x => by simp))

/-- Tensorization by successively summing each coordinate. -/
lemma four_box {d a : ℕ} (f g h k : Box d a → ℕ)
    (hh : ∀ x y, f x*g y ≤ h (fun i => lo (x i) (y i))*k (fun i => hi (x i) (y i))) :
    (∑ x, f x) * (∑ y, g y) ≤ (∑ x, h x) * (∑ y, k y) := by
  induction d with
  | zero =>
    simpa only [Fintype.sum_unique,Subsingleton.elim (α:=Box 0 a) _ default] using hh default default
  | succ d ih =>
    rw [sum_cons f,sum_cons g,sum_cons h,sum_cons k]
    apply four_fin
    intro s t
    apply ih
    intro x y
    have v := hh (Fin.cons s x) (Fin.cons t y)
    have eq (op : Idx a → Idx a → Idx a) :
        (fun i => op ((Fin.cons s x : Box (d+1) a) i) ((Fin.cons t y : Box (d+1) a) i)) =
        Fin.cons (op s t) (fun i => op (x i) (y i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simpa only [eq] using v

end OMA.FerrersMidpoint


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

lemma midpoint_count {k a : ℕ} (l c r : Fin k → ℕ) (hc : ∀ i, l i + r i = 2*c i) :
    pathCount a l * pathCount a r ≤ pathCount a c * pathCount a c := by
  classical
  let weight (b : Fin k → ℕ) (x : Box k a) : ℕ :=
    if Antitone x ∧ ∀ i, (x i).val ≤ b i then 1 else 0
  have he (b : Fin k → ℕ) : pathCount a b = ∑ x, weight b x := by
    simp only [pathCount, weight,card_filter]
  simp only [he]
  apply four_box
  intro x y
  by_cases hx : Antitone x ∧ ∀ i, (x i).val ≤ l i
  · by_cases hy : Antitone y ∧ ∀ i, (y i).val ≤ r i
    · have hmono {i j : Fin k} (h : i ≤ j) : (x j).val ≤ (x i).val ∧ (y j).val ≤ (y i).val :=
        ⟨hx.1 h,hy.1 h⟩
      have hl : Antitone (fun i => lo (x i) (y i)) := by
        intro i j hij
        change ((x j).val+(y j).val)/2 ≤ ((x i).val+(y i).val)/2
        obtain ⟨_,_⟩ := hmono hij
        omega
      have hr : Antitone (fun i => hi (x i) (y i)) := by
        intro i j hij
        change ((x j).val+(y j).val+1)/2 ≤ ((x i).val+(y i).val+1)/2
        obtain ⟨_,_⟩ := hmono hij
        omega
      have hl' (i) : (lo (x i) (y i)).val ≤ c i := by
        dsimp [lo]; have := hx.2 i; have := hy.2 i; have := hc i; omega
      have hr' (i) : (hi (x i) (y i)).val ≤ c i := by
        dsimp [hi]; have := hx.2 i; have := hy.2 i; have := hc i; omega
      simp [weight,hx,hy,hl,hr,hl',hr']
    · simp [weight,hy]
  · simp [weight,hx]

lemma cost_pos {k : ℕ} (a : ℕ) (q : Hist k) : 0 < cost a q := by
  classical
  apply card_pos.mpr
  refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
  · exact antitone_const
  · simp

def transfer {k : ℕ} (q p r : Hist k) (i : Fin (k+1)) := q i - p i + r i

lemma transfer_columns {k : ℕ} (q p r : Hist k) (hp : ∀ i, p i ≤ q i)
    (he : columns p = columns r) : columns (transfer q p r) = columns q := by
  have h : columns (transfer q p r) + columns p = columns q + columns r := by
    unfold columns
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [transfer]; have := hp i; omega
  omega

lemma transfer_area {k : ℕ} (q p r : Hist k) (hp : ∀ i, p i ≤ q i)
    (he : area p = area r) : area (transfer q p r) = area q := by
  have h : area (transfer q p r) + area p = area q + area r := by
    unfold area
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←Nat.mul_add,←Nat.mul_add]
    congr 1
    dsimp [transfer]; have := hp i; omega
  omega

lemma transfer_mid {k : ℕ} (q p r : Hist k) (hp : ∀ i, p i ≤ q i) (hr : ∀ i, r i ≤ q i) (i) :
    transfer q p r i + transfer q r p i = 2*q i := by
  dsimp [transfer]; have := hp i; have := hr i; omega

lemma rows_mid {k : ℕ} (x q y : Hist k) (mid : ∀ j, x j + y j = 2*q j) (i) :
    rows x i + rows y i = 2*rows q i := by
  unfold rows
  rw [←sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp_all

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279

lemma columns_mono {k : ℕ} {p q : Hist k} (hh : ∀ i, p i ≤ q i) : columns p ≤ columns q :=
  sum_le_sum (fun i _ => hh i)

lemma area_mono {k : ℕ} {p q : Hist k} (hh : ∀ i, p i ≤ q i) : area p ≤ area q :=
  sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hh i))

/-- Counting subhistograms by their two sufficient statistics. -/
lemma product_bound {k : ℕ} (q : Hist k) (hr : rigid q) :
    ∏ i, (q i+1) ≤ (columns q+1)*(area q+1) := by
  let H := (i : Fin (k+1)) → Fin (q i+1)
  let vals (x : H) : Hist k := fun i => (x i).val
  have hb (x : H) (i) : vals x i ≤ q i := Nat.le_of_lt_succ (x i).isLt
  let code (x : H) : Fin (columns q+1) × Fin (area q+1) :=
    (⟨_,Nat.lt_succ_of_le (columns_mono (hb x))⟩,⟨_,Nat.lt_succ_of_le (area_mono (hb x))⟩)
  have inj : Function.Injective code := by
    intro x y he
    have c : columns (vals x) = columns (vals y) := congrArg (fun z => z.1.val) he
    have a : area (vals x) = area (vals y) := congrArg (fun z => z.2.val) he
    have h := hr _ _ (hb x) (hb y) c a
    funext i
    exact Fin.ext (congrFun h i)
  simpa [H] using Fintype.card_le_of_injective code inj

def atom {k : ℕ} (j : Fin (k+1)) (n : ℕ) : Hist k := fun i => if j=i then n else 0

lemma columns_atom {k} (j : Fin (k+1)) (n) : columns (atom j n) = n := by simp [columns,atom]
lemma area_atom {k} (j : Fin (k+1)) (n) : area (atom j n) = j.val*n := by
  simp [area,atom,mul_ite]
lemma columns_add {k} (p r : Hist k) :
    columns (fun i => p i + r i) = columns p + columns r := sum_add_distrib
lemma area_add {k} (p r : Hist k) : area (fun i => p i + r i) = area p + area r := by
  simp [area,Nat.mul_add,sum_add_distrib]

/-- Three occupied heights rule out this specific integer exchange. In particular
three heights with at least k columns each cannot occur in a rigid optimizer. -/
lemma no_three {k : ℕ} (q : Hist k) (h : rigid q) (i j l : Fin (k+1)) (hij : i < j) (hjl : j < l) :
    ¬ (l.val-j.val ≤ q i ∧ l.val-i.val ≤ q j ∧ j.val-i.val ≤ q l) := by
  rintro ⟨qi,qj,ql⟩
  have hi : i.val < j.val := hij
  have hj : j.val < l.val := hjl
  let p := fun t => atom i (l.val-j.val) t + atom l (j.val-i.val) t
  let r := atom j (l.val-i.val)
  have hp (t) : p t ≤ q t := by
    by_cases a : i=t <;> by_cases b : l=t
    · exact False.elim ((ne_of_lt (lt_trans hij hjl)) (a.trans b.symm))
    · subst t; simpa [p,atom,b] using qi
    · subst t; simpa [p,atom,a] using ql
    · simp [p,atom,a,b]
  have hr (t) : r t ≤ q t := by
    by_cases a : j=t
    · subst t; simpa [r,atom] using qj
    · simp [r,atom,a]
  have nc : columns p = columns r := by
    simp only [p,r,columns_add,columns_atom]
    omega
  have ac : area p = area r := by
    simp only [p,r,area_add,area_atom]
    zify [Nat.le_of_lt hi,Nat.le_of_lt hj,Nat.le_of_lt (lt_trans hi hj)]
    ring
  have he := congrFun (h p r hp hr nc ac) j
  have hne₁ := ne_of_lt hij
  have hne₂ := ne_of_gt hjl
  simp [p,r,atom,hne₁,hne₂] at he
  omega

/-- At most two indices can have multiplicity at least k. -/
lemma large_bound {k : ℕ} (q : Hist k) (h : rigid q) :
    (univ.filter (fun i => k ≤ q i)).card ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp hn
  have bad (x y z : Fin (k+1)) (hx : k ≤ q x) (hy : k ≤ q y) (hz : k ≤ q z)
      (hxy : x < y) (hyz : y < z) : False := by
    apply no_three q h x y z hxy hyz
    have := z.isLt; have := y.isLt
    exact ⟨by omega,by omega,by omega⟩
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  have h3 := (mem_filter.mp hl).2
  rcases lt_or_gt_of_ne hij with hij | hij <;> rcases lt_or_gt_of_ne hil with hil | hil <;>
    rcases lt_or_gt_of_ne hjl with hjl | hjl
  all_goals first
    | exact bad _ _ _ h1 h2 h3 (by omega) (by omega)
    | exact bad _ _ _ h1 h3 h2 (by omega) (by omega)
    | exact bad _ _ _ h2 h1 h3 (by omega) (by omega)
    | exact bad _ _ _ h2 h3 h1 (by omega) (by omega)
    | exact bad _ _ _ h3 h1 h2 (by omega) (by omega)
    | exact bad _ _ _ h3 h2 h1 (by omega) (by omega)

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

lemma transpose_antitone {k a : ℕ} (x : Box k a) : Antitone (transpose x) := by
  intro j l hjl
  apply Fin.le_iff_val_le_val.mpr
  simp only [transpose]
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  exact lt_of_le_of_lt hjl hi

lemma cell {k a : ℕ} (x : Box k a) (hx : Antitone x) (i : Fin k) (j : Fin a) :
    i.val < (transpose x j).val ↔ j.val < (x i).val := by
  constructor
  · intro hp
    by_contra! h
    have sub : univ.filter (fun t => j.val < (x t).val) ⊆ Iio i := by
      intro t ht
      simp only [mem_Iio]
      by_contra! h'
      exact (not_lt_of_ge h) (lt_of_lt_of_le (mem_filter.mp ht).2 (hx h'))
    have hh := card_le_card sub
    rw [Fin.card_Iio] at hh
    exact (not_lt_of_ge hh) hp
  · intro h
    have sub : Iic i ⊆ univ.filter (fun t => j.val < (x t).val) := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le h (hx (mem_Iic.mp ht))⟩
    have hh := card_le_card sub
    rw [Fin.card_Iic] at hh
    exact hh

lemma eq_of_cells {a : ℕ} {u v : Idx a} (h : ∀ j : Fin a, j.val < u.val ↔ j.val < v.val) : u=v := by
  apply Fin.ext
  by_contra! hn
  have hu := u.isLt
  have hv := v.isLt
  rcases lt_or_gt_of_ne hn with he | he
  · have := h ⟨u.val,by omega⟩; simp [he] at this
  · have := h ⟨v.val,by omega⟩; simp [he] at this

lemma transpose_transpose {k a : ℕ} (x : Box k a) (hx : Antitone x) : transpose (transpose x)=x := by
  funext i
  apply eq_of_cells
  intro j
  rw [cell _ (transpose_antitone _) j i,cell _ hx i j]

lemma transpose_mono {k a : ℕ} (x y : Box k a) (h : ∀ i, x i ≤ y i) :
    ∀ j, transpose x j ≤ transpose y j := by
  intro j
  apply Fin.le_iff_val_le_val.mpr
  simp only [transpose]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (h i)⟩

lemma pathCount_eq_card {k a : ℕ} (b : Box k a) :
    pathCount a (fun i => (b i).val) = Fintype.card {x : Box k a // Antitone x ∧ ∀ i, x i ≤ b i} := by
  classical
  rw [Fintype.card_subtype]
  rfl

lemma transpose_cost {k a : ℕ} (b : Box k a) (hb : Antitone b) :
    pathCount a (fun i => (b i).val) = pathCount k (fun j => (transpose b j).val) := by
  rw [pathCount_eq_card,pathCount_eq_card]
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨transpose x.val,transpose_antitone _,transpose_mono _ _ x.property.2⟩
      invFun := fun y => ⟨transpose y.val,transpose_antitone _,by
        simpa only [transpose_transpose b hb] using transpose_mono _ _ y.property.2⟩
      left_inv := fun x => Subtype.ext (transpose_transpose _ x.property.1)
      right_inv := fun y => Subtype.ext (transpose_transpose _ y.property.1) }

lemma columns_hist {k a : ℕ} (b : Box k a) : columns (histogram b)=a := by
  unfold columns histogram
  simp only [card_eq_sum_ones]
  rw [sum_fiberwise_of_maps_to (t:=univ) (fun _ _ => mem_univ _)]
  simp


lemma count_lt {a : ℕ} (u : Idx a) : (univ.filter (fun j : Fin a => j.val < u.val)).card = u.val := by
  by_cases h : u.val < a
  · have hs : univ.filter (fun j : Fin a => j.val < u.val) = Iio (⟨u.val,h⟩ : Fin a) := by ext j; simp; rfl
    rw [hs,Fin.card_Iio]
  · have hu : u.val = a := by have := u.isLt; omega
    have hs : univ.filter (fun j : Fin a => j.val < u.val)=univ := by
      apply filter_true_of_mem
      intro j _; rw [hu]; exact j.isLt
    rw [hs,card_univ,Fintype.card_fin,hu]

lemma rows_hist {k a : ℕ} (b : Box k a) (hb : Antitone b) : rows (histogram b) = fun i => (b i).val := by
  funext i
  have e : ∀ j : Fin (k+1), (if i.val < j.val then histogram b j else 0) =
      ∑ t ∈ univ.filter (fun t => transpose b t=j), (if i.val < (transpose b t).val then 1 else 0) := by
    intro j
    rw [sum_congr rfl (g:=fun _ => if i.val < j.val then 1 else 0)
      (fun t ht => by rw [(mem_filter.mp ht).2])]
    by_cases h : i.val < j.val <;> simp [histogram,h]
  unfold rows
  simp only [e]
  rw [sum_fiberwise_of_maps_to (t:=univ) (fun _ _ => mem_univ _)]
  simp_rw [cell b hb i]
  rw [←card_filter,count_lt]

lemma area_rows {k : ℕ} (q : Hist k) : ∑ i, rows q i = area q := by
  simp only [rows,area]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter]
  simp [count_lt]

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

def tailMass {k : ℕ} (q : Hist k) (i : ℕ) := ∑ j, if i ≤ j.val then q j else 0

lemma split_tail {k : ℕ} (q : Hist k) (i : Fin (k+1)) :
    tailMass q i.val = q i + tailMass q (i.val+1) := by
  let atI := fun j : Fin (k+1) => if i=j then q j else 0
  have eqI : ∑ j, atI j = q i := by simp [atI]
  rw [←eqI]
  unfold tailMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases eq : i=j
  · subst j; simp [atI]
  · have ne : i.val ≠ j.val := by exact fun e => eq (Fin.ext e)
    have iff : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
    simp [atI,eq,iff]

lemma rows_injective {k : ℕ} (q r : Hist k) (nc : columns q = columns r)
    (e : rows q = rows r) : q=r := by
  have ht (i : ℕ) : tailMass q i = tailMass r i := by
    cases i with
    | zero => simpa [tailMass,columns] using nc
    | succ i =>
      by_cases hi : i < k
      · exact congrFun e ⟨i,hi⟩
      · have hz (p : Hist k) : tailMass p (i+1) = 0 := by
          apply sum_eq_zero
          intro j _
          have := j.isLt
          exact if_neg (by omega)
        rw [hz,hz]
  funext i
  have h := ht i.val
  rw [split_tail q i,split_tail r i,ht (i.val+1)] at h
  omega

def rowBox {k : ℕ} (a : ℕ) (q : Hist k) : Box k a :=
  fun i => ⟨min a (rows q i),by omega⟩

lemma row_le {k : ℕ} (q : Hist k) (i : Fin k) : rows q i ≤ columns q := by
  apply sum_le_sum
  intro j _
  split <;> omega

lemma rowBox_val {k a : ℕ} (q : Hist k) (c : columns q=a) (i : Fin k) : (rowBox a q i).val=rows q i := by
  exact min_eq_right (c ▸ row_le q i)

lemma rowBox_anti {k : ℕ} (a : ℕ) (q : Hist k) : Antitone (rowBox a q) := by
  intro i j hij
  apply Fin.le_iff_val_le_val.mpr
  apply min_le_min_left
  apply sum_le_sum
  intro t _
  by_cases h : j.val < t.val
  · simp [h,show i.val < t.val from lt_of_le_of_lt hij h]
  · simp [h]

lemma hist_rowBox {k a : ℕ} (q : Hist k) (c : columns q=a) : histogram (rowBox a q)=q := by
  apply rows_injective
  · rw [columns_hist,c]
  · rw [rows_hist _ (rowBox_anti _ _)]
    funext i
    exact rowBox_val q c i

lemma rowBox_hist {k a : ℕ} (b : Box k a) (hb : Antitone b) : rowBox a (histogram b)=b := by
  funext i
  apply Fin.ext
  rw [rowBox_val _ (columns_hist _),rows_hist b hb]

def squares {k a : ℕ} (b : Box k a) := ∑ i, (b i).val^2
def symEnergy {k a : ℕ} (b : Box k a) := squares b + squares (transpose b)
def squareMass {k : ℕ} (q : Hist k) := ∑ j, j.val^2 * q j

lemma squareMass_hist {k a : ℕ} (b : Box k a) : squareMass (histogram b) = squares (transpose b) := by
  unfold squareMass squares
  have h (j : Fin (k+1)) : j.val^2 * histogram b j =
      ∑ t ∈ univ.filter (fun t => transpose b t=j), (transpose b t).val^2 := by
    rw [sum_congr rfl (g:=fun _ => j.val^2) (fun t ht => by rw [(mem_filter.mp ht).2])]
    simp [histogram,Nat.mul_comm]
  simp_rw [h]
  apply sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)

lemma area_transpose {k a : ℕ} (b : Box k a) (hb : Antitone b) :
    ∑ j, (transpose b j).val = ∑ i, (b i).val := by
  calc
    _ = area (histogram b) := by
      unfold area histogram
      have eq (j : Fin (k+1)) : j.val * (univ.filter (fun t => transpose b t=j)).card =
          ∑ t ∈ univ.filter (fun t => transpose b t=j), (transpose b t).val := by
        rw [sum_congr rfl (g:=fun _ => j.val) (fun t ht => by rw [(mem_filter.mp ht).2])]
        simp [Nat.mul_comm]
      simp_rw [eq]
      symm
      apply sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
    _ = _ := by rw [←area_rows,rows_hist b hb]

lemma count_rowBox {k a : ℕ} (q : Hist k) (c : columns q=a) : countBox (rowBox a q) = cost a q := by
  simp only [countBox,cost,rowBox_val q c]

lemma size_rowBox {k a : ℕ} (q : Hist k) (c : columns q=a) : sizeBox (rowBox a q)=area q := by
  simp only [sizeBox,rowBox_val q c,area_rows]

lemma sym_strict {k a : ℕ} (x q y : Hist k) (cx : columns x=a) (cq : columns q=a) (cy : columns y=a)
    (mid : ∀ i,x i+y i=2*q i) (hne : x≠y) :
    2*symEnergy (rowBox a q) < symEnergy (rowBox a x) + symEnergy (rowBox a y) := by
  have rowmid := rows_mid x q y mid
  have rn : rows x ≠ rows y := fun h => hne (rows_injective x y (cx.trans cy.symm) h)
  have strict : 2*(∑ i, (rows q i)^2) < (∑ i, (rows x i)^2) + ∑ i, (rows y i)^2 := by
    rw [Finset.mul_sum,←sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      have he := rowmid i
      nlinarith only [sq_nonneg ((rows x i : ℤ)-rows y i),congrArg (fun v : ℕ => v^2) he]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp rn
      refine ⟨i,mem_univ _,?_⟩
      have hs : (rows x i : ℤ)-rows y i≠0 := sub_ne_zero.mpr (by exact_mod_cast hi)
      nlinarith only [sq_pos_of_ne_zero hs,congrArg (fun v : ℕ => v^2) (rowmid i)]
  have mass : squareMass x + squareMass y = 2*squareMass q := by
    unfold squareMass
    rw [←sum_add_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←Nat.mul_add,mid]; ring
  unfold symEnergy
  rw [←squareMass_hist (rowBox a x),←squareMass_hist (rowBox a q),←squareMass_hist (rowBox a y)]
  simp only [hist_rowBox x cx,hist_rowBox y cy,hist_rowBox q cq,squares,
    rowBox_val x cx,rowBox_val y cy,rowBox_val q cq]
  omega

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

def extremal {k a : ℕ} (b : Box k a) : Prop := Antitone b ∧
  ∀ z : Box k a, Antitone z → sizeBox z=sizeBox b →
    countBox b ≤ countBox z ∧ (countBox z=countBox b → symEnergy z ≤ symEnergy b)

lemma pick {k a : ℕ} (source : Box k a) (h : Antitone source) :
    ∃ b : Box k a, sizeBox b=sizeBox source ∧ extremal b := by
  classical
  let F := univ.filter (fun z : Box k a => Antitone z ∧ sizeBox z=sizeBox source)
  have f : source ∈ F := mem_filter.mpr ⟨mem_univ _,h,rfl⟩
  obtain ⟨v,hv,hm⟩ := F.exists_min_image countBox ⟨source,f⟩
  let M := F.filter (fun z => countBox z=countBox v)
  have vM : v ∈ M := mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨b,hb,he⟩ := M.exists_max_image symEnergy ⟨v,vM⟩
  obtain ⟨bf,bc⟩ := mem_filter.mp hb
  obtain ⟨ba,bs⟩ := (mem_filter.mp bf).2
  refine ⟨b,bs,ba,?_⟩
  intro z za zs
  have zf : z ∈ F := mem_filter.mpr ⟨mem_univ _,za,zs.trans bs⟩
  exact ⟨bc.trans_le (hm _ zf), fun c => he _ (mem_filter.mpr ⟨zf,c.trans bc⟩)⟩

lemma transpose_extremal {k a : ℕ} (b : Box k a) (e : extremal b) : extremal (transpose b) := by
  refine ⟨transpose_antitone _,?_⟩
  intro z za zs
  have sb : sizeBox (transpose b)=sizeBox b := area_transpose b e.1
  have sz : sizeBox (transpose z)=sizeBox z := area_transpose z za
  have cb : countBox (transpose b)=countBox b := (transpose_cost b e.1).symm
  have cz : countBox (transpose z)=countBox z := (transpose_cost z za).symm
  have h := e.2 _ (transpose_antitone z) (sz.trans (zs.trans sb))
  rw [cz] at h
  rw [cb]
  refine ⟨h.1,fun hz => ?_⟩
  have he := h.2 hz
  simpa only [symEnergy,transpose_transpose _ za,transpose_transpose _ e.1,Nat.add_comm]
    using he

lemma rigid_of_extremal {k a : ℕ} (b : Box k a) (hb : extremal b) : rigid (histogram b) := by
  let q := histogram b
  have cq : columns q = a := columns_hist b
  have qb : rowBox a q = b := rowBox_hist b hb.1
  have sq : area q = sizeBox b := by rw [←size_rowBox q cq,qb]
  have cc : cost a q = countBox b := by rw [←count_rowBox q cq,qb]
  intro p r hp hr nc ac
  by_contra hn
  let x := transfer q p r
  let y := transfer q r p
  have cx : columns x = a := (transfer_columns q p r hp nc).trans cq
  have cy : columns y = a := (transfer_columns q r p hr nc.symm).trans cq
  have sx : sizeBox (rowBox a x)=sizeBox b := (size_rowBox x cx).trans ((transfer_area q p r hp ac).trans sq)
  have sy : sizeBox (rowBox a y)=sizeBox b := (size_rowBox y cy).trans ((transfer_area q r p hr ac.symm).trans sq)
  have bx := hb.2 _ (rowBox_anti _ _) sx
  have by' := hb.2 _ (rowBox_anti _ _) sy
  rw [count_rowBox x cx,←cc] at bx
  rw [count_rowBox y cy,←cc] at by'
  have mid : ∀ i, x i+y i=2*q i := transfer_mid q p r hp hr
  have gap : cost a x * cost a y ≤ cost a q * cost a q := midpoint_count _ _ _ (rows_mid x q y mid)
  have pos := cost_pos a q
  have eqx : cost a x=cost a q := by
    by_contra! ne
    have := Nat.mul_lt_mul_of_pos_right (show cost a q < cost a x by have := bx.1; omega) pos
    have := Nat.mul_le_mul_left (cost a x) by'.1
    omega
  rw [eqx] at gap
  have eqy := le_antisymm (Nat.le_of_mul_le_mul_left gap pos) by'.1
  have ex := bx.2 eqx
  have ey := by'.2 eqy
  have ne : x≠y := by
    intro hh
    apply hn
    funext i
    have h : transfer q p r i = transfer q r p i := congrFun hh i
    dsimp [transfer] at h
    have := hp i; have := hr i; omega
  have he := sym_strict x q y cx cq cy mid ne
  rw [qb] at he
  omega

lemma hist_bounds {k a : ℕ} (b : Box k a) (hb : extremal b) :
    rigid (histogram b) ∧
    (∏ j, (histogram b j+1)) ≤ (a+1)*(sizeBox b+1) ∧
    (univ.filter (fun j => k ≤ histogram b j)).card ≤ 2 := by
  have h := rigid_of_extremal b hb
  have e : area (histogram b) = sizeBox b := by rw [←area_rows,rows_hist _ hb.1]; rfl
  exact ⟨h,by simpa [columns_hist,e] using product_bound _ h,large_bound _ h⟩

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

lemma template {k a s : ℕ} (hk : 0 < k) (q : Hist k) (cq : columns q=a) (aq : area q=s) (hr : rigid q) :
    ∃ i j : Fin (k+1), i<j ∧ ∃ v : Fin (k+1) → Fin k, complete a s i j v=q := by
  classical
  let heavy := univ.filter (fun t => k≤q t)
  have hd : heavy.card ≤ 2 := large_bound q hr
  have hc : 2 ≤ (univ : Finset (Fin (k+1))).card := by simp; omega
  obtain ⟨P,hP,_,cP⟩ := exists_subsuperset_card_eq (subset_univ heavy) hd hc
  obtain ⟨i,j,ne,eP⟩ := card_eq_two.mp cP
  have pair : ∃ i j : Fin (k+1), i<j ∧ P={i,j} := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,lt,eP⟩
    · exact ⟨j,i,gt,eP.trans (by ext x; simp [or_comm])⟩
  obtain ⟨i,j,lt,eqP⟩ := pair
  let v : Fin (k+1) → Fin k := fun t => ⟨q t % k,Nat.mod_lt _ hk⟩
  let small : Hist k := fun t => if t=i ∨ t=j then 0 else (v t).val
  have neq : i≠j := ne_of_lt lt
  have ht (t) (e : ¬(t=i ∨ t=j)) : (v t).val=q t := by
    apply Nat.mod_eq_of_lt
    by_contra! ge
    have mem := hP (mem_filter.mpr ⟨mem_univ t,ge⟩)
    simp [eqP,e] at mem
  have recon : q = fun t => small t + (atom i (q i) t + atom j (q j) t) := by
    funext t
    by_cases hi : t=i <;> by_cases hj : t=j
    · omega
    · subst t; simp [small,atom,Ne.symm neq]
    · subst t; simp [small,atom,neq]
    · simp [small,atom,hi,hj,Ne.symm hi,Ne.symm hj,ht t (by simp [hi,hj])]
  have c : columns small + (q i+q j)=a := by
    conv_rhs => rw [←cq,recon]
    simp only [columns_add,columns_atom]
  have m : area small + (i.val*q i+j.val*q j)=s := by
    conv_rhs => rw [←aq,recon]
    simp only [area_add,area_atom]
  have nc : a-columns small=q i+q j := by omega
  have n : (s-area small-i.val*(q i+q j))/(j.val-i.val)=q j := by
    have h : s-area small-i.val*(q i+q j)=(j.val-i.val)*q j := by
      rw [show s-area small=i.val*q i+j.val*q j by omega,Nat.mul_add,Nat.sub_mul]
      have : i.val*q j ≤ j.val*q j := Nat.mul_le_mul_right _ (le_of_lt lt)
      omega
    rw [h,Nat.mul_div_cancel_left]
    exact Nat.sub_pos_of_lt lt
  refine ⟨i,j,lt,v,?_⟩
  funext t
  change (if t=i then (a-columns small)-((s-area small-i.val*(a-columns small))/(j.val-i.val))
    else if t=j then (s-area small-i.val*(a-columns small))/(j.val-i.val) else small t) = q t
  rw [nc,n]
  by_cases hi : t=i
  · subst t; simp
  · by_cases hj : t=j
    · subst t; simp [hi]
    · simp [small,hi,hj,ht t (by simp [hi,hj])]

end OMA.FerrersMin


namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint

def step (cap : ℕ) (f : ℕ → ℕ) (u : ℕ) := ∑ t ∈ range (min cap u+1), f t

def run : List ℕ → ℕ → ℕ
  | [] => fun _ => 1
  | cap :: rest => step cap (run rest)

def allowed {d a : ℕ} (b x : Box d a) (u : ℕ) : Prop :=
  Antitone x ∧ ∀ i, x i ≤ b i ∧ (x i).val ≤ u

lemma allowed_cons {d a : ℕ} (b : Box (d+1) a) (x : Box d a) (s : Idx a) (u) :
    allowed b (Fin.cons s x) u ↔ s.val ≤ min (b 0).val u ∧ allowed (fun i => b i.succ) x s.val := by
  constructor
  · rintro ⟨h,v⟩
    have h0 := v 0
    simp only [Fin.cons_zero] at h0
    refine ⟨le_min h0.1 h0.2,?_,?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using h (Fin.succ_le_succ_iff.mpr hij)
    · intro i
      exact ⟨(v i.succ).1,by change x i ≤ s; simpa only [Fin.cons_succ,Fin.cons_zero] using h (Fin.zero_le i.succ)⟩
  · rintro ⟨hu,h,v⟩
    refine ⟨?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j _
        refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · exact (v j).2
      · intro j hij
        refine Fin.cases ?_ (fun j hj => ?_) j hij
        · intro he; change i.val+1 ≤ 0 at he; omega
        · exact h (Fin.succ_le_succ_iff.mp hj)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change s.val ≤ (b 0).val ∧ s.val ≤ u
        exact le_min_iff.mp hu
      · exact ⟨(v i).1,le_trans (v i).2 (le_trans hu (min_le_right _ _))⟩

noncomputable def counted {d a : ℕ} (b : Box d a) (u : ℕ) :=
  ∑ x : Box d a, @ite ℕ (allowed b x u) (Classical.propDecidable _) 1 0

lemma counted_run {d a : ℕ} (b : Box d a) (u : ℕ) :
    counted b u = run (List.ofFn (fun i => (b i).val)) u := by
  classical
  induction d generalizing u with
  | zero =>
    simp [counted,run,allowed,Antitone]
  | succ d ih =>
    unfold counted
    rw [sum_cons,List.ofFn_succ]
    simp only [run,step]
    have inner (t : Idx a) :
        (∑ y : Box d a, if allowed b (Fin.cons t y) u then 1 else 0) =
        if t.val ≤ min (b 0).val u then
          run (List.ofFn (fun i : Fin d => (b i.succ).val)) t.val else 0 := by
      simp_rw [allowed_cons]
      by_cases ht : t.val ≤ min (b 0).val u
      · simp only [ht,true_and,if_true]
        exact ih _ _
      · simp [ht]
    simp only [inner]
    let f := run (List.ofFn (fun i : Fin d => (b i.succ).val))
    change (∑ t : Fin (a+1), if t.val ≤ min (b 0).val u then f t.val else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ min (b 0).val u then f t else 0)]
    rw [←sum_filter]
    have eq : (range (a+1)).filter (fun t => t ≤ min (b 0).val u) = range (min (b 0).val u+1) := by
      ext t; simp only [mem_filter,mem_range]; have := (b 0).isLt; omega
    rw [eq]

lemma count_run {d a : ℕ} (b : Box d a) : countBox b = run (List.ofFn (fun i => (b i).val)) a := by
  rw [←counted_run]
  classical
  simp only [countBox,pathCount,card_filter,counted]
  apply sum_congr rfl
  intro x _
  have v : allowed b x a ↔ Antitone x ∧ ∀ i, (x i).val ≤ (b i).val := by
    simp only [allowed,Fin.le_iff_val_le_val,and_iff_left (Nat.le_of_lt_succ (x _).isLt)]
  simp only [v]

/-- The transition through n+1 consecutive equal upper bounds after the previous height
and the bound have been combined into m. -/
def block (n m : ℕ) (f : ℕ → ℕ) := ∑ t ∈ range (m+1), (m-t+n).choose n * f t

lemma block_pascal (n m : ℕ) (f : ℕ → ℕ) :
    block (n+1) (m+1) f = block (n+1) m f + block n (m+1) f := by
  unfold block
  rw [sum_range_succ (n:=m+1), sum_range_succ (n:=m+1)]
  conv_rhs => rw [←Nat.add_assoc,←sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h : m+1-i=m-i+1 := by have := mem_range.mp hi; omega
    rw [h,show m-i+1+(n+1)=(m-i+(n+1))+1 by omega,Nat.choose_succ_succ]
    rw [show m-i+1+n=m-i+(n+1) by omega]
    ring
  · simp

lemma block_sum (n m : ℕ) (f : ℕ → ℕ) : ∑ t ∈ range (m+1), block n t f = block (n+1) m f := by
  induction m with
  | zero => simp [block]
  | succ m ih => rw [sum_range_succ,ih,block_pascal]

lemma repeated (n cap u : ℕ) (rest : List ℕ) :
    run (List.replicate (n+1) cap ++ rest) u = block n (min cap u) (run rest) := by
  induction n generalizing u with
  | zero => simp [run,step,block]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,run]
    unfold step
    rw [←block_sum]
    apply sum_congr rfl
    intro t ht
    have h : t ≤ cap := by have := mem_range.mp ht; omega
    rw [ih,min_eq_right h]

end OMA.FerrersMin

namespace OMA.FerrersMin
open OMA.S_mo_331279 OMA.FerrersMidpoint

lemma structured_extremal {k a : ℕ} (b : Box k a) (hb : extremal b) : structured b := by
  obtain ⟨hr,hp,hn⟩ := hist_bounds b hb
  refine ⟨hr,hp,hn,?_⟩
  intro hk
  apply template hk _ (columns_hist _) _ hr
  rw [←area_rows,rows_hist b hb.1]; rfl

/-- Evaluate along the smaller axis by grouping runs of equal caps with repeated. -/
lemma count_columns {k a : ℕ} (b : Box k a) (hb : Antitone b) :
    countBox b = run (List.ofFn (fun j => (transpose b j).val)) k :=
  (transpose_cost b hb).trans (count_run _)

end OMA.FerrersMin

open OMA.FerrersMin in
theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  intro k a source hs
  obtain ⟨b,s,he⟩ := pick source hs
  exact ⟨b,he.1,s,fun z hz sz => (he.2 z hz (sz.trans s.symm)).1,
    structured_extremal b he,structured_extremal _ (transpose_extremal b he)⟩
