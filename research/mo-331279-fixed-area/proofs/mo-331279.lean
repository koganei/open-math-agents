import OMAStatements.S_mo_331279
import Mathlib

/-! A shifted application of the Ahlswede–Daykin inequality gives integer
midpoint log-concavity. An energy-maximizing minimum has distinct subprofile
sums. This gives a logarithmic support bound and two free column heights.
Hockey-stick summation gives an exact quadratic-time scoring recurrence.
The proof includes transposition and a closed formula for two rows. -/
namespace OMA.S_mo_331279
open Finset Classical
open scoped FinsetFamily
noncomputable section

@[simp] theorem mem_paths {k} {h f : Fin k → ℕ} : f ∈ paths h ↔ Monotone f ∧ f ≤ h := by
  simp only [paths,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
  exact and_comm

theorem count_pos {k} (h : Fin k → ℕ) : 0<count h := by
  apply card_pos.mpr
  exact ⟨fun _ => 0,mem_paths.mpr ⟨monotone_const,fun _ => Nat.zero_le _⟩⟩

def liftPath {k : ℕ} : (Fin k → ℕ) ↪ (Fin k → ℕ) where
  toFun f i := f i+1
  inj' := by intro f g eq;funext i;exact Nat.add_right_cancel (congrFun eq i)

def low {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) := min (a i) (b i+1)

def high {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) := max (a i-1) (b i)

/-- Apply Daykin's four-functions cardinality inequality to two path
families, placing the second one a unit above the first. -/
theorem transfer {k : ℕ} (a b : Fin k → ℕ) :
    count a*count b ≤ count (low a b)*count (high a b) := by
  classical
  let L := paths a
  let R := (paths b).map liftPath
  have hcap : L ⊼ R ⊆ paths (low a b) := by
    apply infs_subset_iff.mpr
    intro f hf g hg
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hg
    obtain ⟨fm,fb⟩ := mem_paths.mp hf
    obtain ⟨zm,zb⟩ := mem_paths.mp hz
    apply mem_paths.mpr
    refine ⟨fm.inf (fun _ _ h => Nat.add_le_add_right (zm h) 1),?_⟩
    exact fun i => min_le_min (fb i) (Nat.add_le_add_right (zb i) 1)
  have hcup : L ⊻ R ⊆ (paths (high a b)).map liftPath := by
    apply sups_subset_iff.mpr
    intro f hf g hg
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hg
    obtain ⟨fm,fb⟩ := mem_paths.mp hf
    obtain ⟨zm,zb⟩ := mem_paths.mp hz
    let w (i : Fin k) := max (f i-1) (z i)
    apply mem_map.mpr
    refine ⟨w,mem_paths.mpr ⟨(fun _ _ h => max_le_max (Nat.sub_le_sub_right (fm h) 1) (zm h)),
      fun i => max_le_max (Nat.sub_le_sub_right (fb i) 1) (zb i)⟩,?_⟩
    funext i
    change max (f i-1) (z i)+1=max (f i) (z i+1)
    omega
  have H := (le_card_infs_mul_card_sups L R).trans
    (Nat.mul_le_mul (card_le_card hcap) (card_le_card hcup))
  simpa [L,R,count] using H

theorem balance_scalar (a b : ℕ) : min a (b+1) + max (a-1) b = a+b := by omega

theorem closer (a b r : ℕ) (h₁ : a≤b+2*(r+1)) (h₂ : b≤a+2*(r+1))
    (par : Even (a+b)) :
    let l := min a (b+1)
    let h := max (a-1) b
    let u := min h (l+1)
    let v := max (h-1) l
    u≤v+2*r ∧ v≤u+2*r := by
  obtain ⟨c,hc⟩ := par
  dsimp only
  omega

theorem centered {k : ℕ} (z : Fin k → ℕ) (r : ℕ) (a b : Fin k → ℕ)
    (hs : ∀ i,a i+b i=2*z i) (hr : ∀ i,a i≤b i+2*r ∧ b i≤a i+2*r) :
    count a*count b ≤ count z^2 := by
  induction r generalizing a b with
  | zero =>
    have e (i : Fin k) : a i=z i ∧ b i=z i := by have := hr i;have := hs i;omega
    rw [funext (fun i => (e i).1),funext (fun i => (e i).2),sq]
  | succ r ih =>
    let l := low a b
    let h := high a b
    apply (transfer a b).trans
    rw [Nat.mul_comm]
    apply (transfer h l).trans
    apply ih
    · intro i
      change min (h i) (l i+1) + max (h i-1) (l i) = _
      rw [balance_scalar,Nat.add_comm]
      exact (balance_scalar (a i) (b i)).trans (hs i)
    · intro i
      exact closer _ _ _ (hr i).1 (hr i).2 ⟨z i,by rw [hs i,two_mul]⟩

/-- Integer midpoint log-concavity, including unequal rowwise perturbations. -/
theorem midpoint {k : ℕ} {a b z : Fin k → ℕ} (hs : ∀ i,a i+b i=2*z i) :
    count a*count b ≤ count z^2 := by
  let r := ∑ i,z i
  apply centered z r a b hs
  intro i
  have hi : z i≤r := single_le_sum (s:=univ) (f:=z) (fun j _ => Nat.zero_le _) (mem_univ i)
  have := hs i
  omega

def ways {k} (c : Columns k) := count (row c)

theorem suffix_size (k d : ℕ) (hd : d ≤ k) :
    (∑ i : Fin k,if k ≤ i.val+d then 1 else 0) = d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i+d then 1 else 0)]
  rw [sum_boole]
  have eq : (range k).filter (fun i => k ≤ i+d) = Ico (k-d) k := by
    ext i;simp;omega
  rw [eq,Nat.card_Ico];change k-(k-d)=d;omega

theorem row_monotone {k} (c : Columns k) : Monotone (row c) := by
  intro i j hij
  apply sum_le_sum;intro d _
  have h : i.val ≤ j.val := hij
  split_ifs <;> omega

theorem row_le_width {k} (c : Columns k) (i : Fin k) : row c i ≤ width c := by
  apply sum_le_sum;intro d _;split_ifs <;> omega

theorem row_area {k} (c : Columns k) : ∑ i,row c i = area c := by
  unfold row area
  rw [sum_comm]
  apply sum_congr rfl;intro d _
  calc
    _ = ∑ i : Fin k,(if k ≤ i.val+d.val then 1 else 0)*c d := by simp [ite_mul]
    _ = _ := by rw [←sum_mul,suffix_size k d (by omega)]

def columnHeight {k a : ℕ} (h : Fin k → ℕ) (j : Fin a) : Fin (k+1) :=
  ⟨(univ.filter (fun i => j.val < h i)).card,Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun i : Fin k => j.val < h i)))⟩

def histogram {k a : ℕ} (h : Fin k → ℕ) : Columns k := fun d =>
  ∑ j : Fin a,if columnHeight h j=d then 1 else 0

theorem hist_width {k a : ℕ} (h : Fin k → ℕ) : width (histogram (a:=a) h)=a := by
  unfold width histogram;rw [sum_comm];simp

theorem col_cut {k a : ℕ} (h : Fin k → ℕ) (hm : Monotone h) (i : Fin k) (j : Fin a) :
    k ≤ i.val + (columnHeight h j).val ↔ j.val < h i := by
  have suffix (d : ℕ) (hd : d ≤ k) :
      (univ.filter (fun x : Fin k => d ≤ x.val)).card = k-d := by
    have e := suffix_size k (k-d) (by omega)
    rw [sum_boole] at e
    change (univ.filter (fun x : Fin k => k ≤ x.val+(k-d))).card=k-d at e
    rw [←e];apply congrArg Finset.card
    apply filter_congr;intro x _;omega
  change k ≤ i.val+(univ.filter (fun x : Fin k => j.val < h x)).card ↔ _
  constructor
  · intro bound
    by_contra! hh
    have sub : univ.filter (fun x : Fin k => j.val < h x) ⊆ univ.filter (fun x : Fin k => i.val+1 ≤ x.val) := by
      intro x hx
      have fx := (mem_filter.mp hx).2
      apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
      by_contra! nle
      have xx : x ≤ i := by change x.val ≤ i.val;omega
      have := hm xx;omega
    have le := card_le_card sub
    rw [suffix (i.val+1) i.isLt] at le
    omega
  · intro hji
    have sub : univ.filter (fun x : Fin k => i.val ≤ x.val) ⊆ univ.filter (fun x : Fin k => j.val < h x) := by
      intro x hx;exact mem_filter.mpr ⟨mem_univ _,hji.trans_le (hm ((mem_filter.mp hx).2 : i ≤ x))⟩
    have le := card_le_card sub
    rw [suffix i.val i.isLt.le] at le
    omega

theorem hist_row {k a : ℕ} (h : Fin k → ℕ) (hm : Monotone h) (hb : ∀ i,h i ≤ a) :
    row (histogram (a:=a) h)=h := by
  funext i
  unfold row histogram
  simp only [ite_sum_zero]
  rw [sum_comm]
  have E (j : Fin a) :
      (∑ d : Fin (k+1), if k ≤ i.val+d.val then (if columnHeight h j=d then 1 else 0) else 0) =
      if j.val < h i then 1 else 0 := by
    have swap (d : Fin (k+1)) : (if k ≤ i.val+d.val then (if columnHeight h j=d then 1 else 0) else 0) =
        if columnHeight h j=d then (if k ≤ i.val+d.val then 1 else 0) else 0 := by split_ifs <;> rfl
    simp only [swap,sum_ite_eq,mem_univ,if_true,col_cut h hm i j]
  simp only [E]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < h i then 1 else 0),sum_boole]
  have eq : (range a).filter (fun j => j < h i) = range (h i) := by ext j;simp;have := hb i;omega
  rw [eq,card_range];rfl

theorem hist_area {k a : ℕ} (h : Fin k → ℕ) (hm : Monotone h) (hb : ∀ i,h i ≤ a) :
    area (histogram (a:=a) h) = ∑ i,h i := by rw [←row_area,hist_row h hm hb]

def feasible (k a s : ℕ) : Finset (Columns k) :=
  (Fintype.piFinset (fun _ => range (a+1))).filter (fun c => width c=a ∧ area c=s)

theorem slot_le_width {k} (c : Columns k) (i : Fin (k+1)) : c i ≤ width c :=
  single_le_sum (s:=univ) (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)

@[simp] theorem mem_feasible {k a s} {c : Columns k} :
    c ∈ feasible k a s ↔ width c=a ∧ area c=s := by
  simp only [feasible,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨fun i => h.1 ▸ slot_le_width c i,h⟩⟩

def energy {k} (c : Columns k) := ∑ j,(c j)^2

def optimal {k} (a s : ℕ) (c : Columns k) :=
  c ∈ feasible k a s ∧ ∀ d ∈ feasible k a s,ways c ≤ ways d

theorem max_energy {k a s} (h : (feasible k a s).Nonempty) :
    ∃ c : Columns k, optimal a s c ∧ ∀ d : Columns k,optimal a s d → energy d ≤ energy c := by
  let F := feasible k a s
  obtain ⟨c,hc,mc⟩ := exists_min_image F ways h
  let T := F.filter (fun d => ways d=ways c)
  have hT : c ∈ T := mem_filter.mpr ⟨hc,rfl⟩
  obtain ⟨v,hv,mv⟩ := exists_max_image T energy ⟨c,hT⟩
  have vm := mem_filter.mp hv
  refine ⟨v,⟨vm.1,fun d hd => vm.2 ▸ mc d hd⟩,?_⟩
  intro d opt
  exact mv d (mem_filter.mpr ⟨opt.1,le_antisymm (opt.2 c hc) (mc d opt.1)⟩)

theorem width_add {k} (c d : Columns k) : width (c+d)=width c+width d := by simp [width,sum_add_distrib]

theorem area_add {k} (c d : Columns k) : area (c+d)=area c+area d := by simp [area,mul_add,sum_add_distrib]

theorem row_add {k} (c d : Columns k) : row (c+d)=row c+row d := by
  funext i;unfold row;rw [Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl;intro j _;split_ifs <;> simp

theorem square_mid (a b c : ℕ) (h : a+b=c+c) :
    2*c^2 ≤ a^2+b^2 ∧ (a≠b → 2*c^2 < a^2+b^2) := by
  have e : (a:ℤ)+b=c+c := by exact_mod_cast h
  have eq : ((a:ℤ)-(b:ℤ))^2 = 2*((a:ℤ)^2+b^2-2*c^2) := by
    linear_combination -((a:ℤ)+b+2*c)*e
  constructor
  · exact_mod_cast (show 2*(c:ℤ)^2 ≤ (a:ℤ)^2+b^2 by linarith [sq_nonneg ((a:ℤ)-b)])
  · intro ne
    have nz : (a:ℤ)-b≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    exact_mod_cast (show 2*(c:ℤ)^2 < (a:ℤ)^2+b^2 by linarith [sq_pos_of_ne_zero nz])

theorem no_exchange {k a s} {c : Columns k} (oc : optimal a s c)
    (maxE : ∀ d : Columns k,optimal a s d → energy d ≤ energy c) : uniqueSubcolumns c := by
  intro u v hu hv hw ha
  let p : Columns k := c-u+v
  let q : Columns k := c-v+u
  have pu : p+u=c+v := by funext i;change c i-u i+v i+u i=c i+v i;have le : u i ≤ c i := hu i;omega
  have qv : q+v=c+u := by funext i;change c i-v i+u i+v i=c i+u i;have le : v i ≤ c i := hv i;omega
  have pq : p+q=c+c := by funext i;have h₁ := congrFun pu i;have h₂ := congrFun qv i;simp only [Pi.add_apply] at *;omega
  have params := mem_feasible.mp oc.1
  have member (x y z : Columns k) (h : x+y=c+z) (w : width y=width z) (ar : area y=area z) :
      x ∈ feasible k a s := by
    have W := congrArg width h
    have A := congrArg area h
    simp only [width_add] at W
    simp only [area_add] at A
    apply mem_feasible.mpr;omega
  have hp := member p u v pu hw ha
  have hq := member q v u qv hw.symm ha.symm
  have cmp : ways p*ways q ≤ ways c^2 := by
    apply midpoint;intro i
    have H := congrFun (congrArg row pq) i
    simpa only [row_add,Pi.add_apply,two_mul] using H
  have pmin := oc.2 p hp
  have qmin := oc.2 q hq
  have pos := count_pos (row c)
  change 0 < ways c at pos
  have equal (x y : ℕ) (hx : ways c ≤ x) (hy : ways c ≤ y) (hm : x*y ≤ ways c^2) : x=ways c := by
    apply le_antisymm _ hx
    exact Nat.le_of_mul_le_mul_right (by simpa only [sq] using (Nat.mul_le_mul_left x hy).trans hm) pos
  have op : optimal a s p := ⟨hp,(equal _ _ pmin qmin cmp) ▸ oc.2⟩
  have oq : optimal a s q := ⟨hq,(equal _ _ qmin pmin (Nat.mul_comm _ _ ▸ cmp)) ▸ oc.2⟩
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have di (j : Fin (k+1)) := square_mid _ _ _ (congrFun pq j : p j+q j=c j+c j)
  have neq : p i≠q i := by
    have a := congrFun pu i;have b := congrFun qv i;simp only [Pi.add_apply] at a b;omega
  have strict := sum_lt_sum (s:=univ) (fun j _ => (di j).1) ⟨i,mem_univ _,(di i).2 neq⟩
  simp only [sum_add_distrib,←mul_sum] at strict
  change 2*energy c < energy p+energy q at strict
  have := maxE p op;have := maxE q oq;omega

theorem exists_distinct {k a s} (h : (feasible k a s).Nonempty) :
    ∃ c : Columns k,optimal a s c ∧ uniqueSubcolumns c := by
  obtain ⟨c,oc,maxE⟩ := max_energy h
  exact ⟨c,oc,no_exchange oc maxE⟩

def large {k} (c : Columns k) := univ.filter (fun j => k ≤ c j)

@[simp] theorem width_slot {k} (j : Fin (k+1)) (q : ℕ) : width (oneSlot j q)=q := by simp [width,oneSlot]

@[simp] theorem area_slot {k} (j : Fin (k+1)) (q : ℕ) : area (oneSlot j q)=j.val*q := by simp [area,oneSlot,mul_ite]

theorem feasible_nonempty {k a s : ℕ} (h : s ≤ a*k) : (feasible k a s).Nonempty := by
  induction a generalizing s with
  | zero =>
    have hs : s=0 := by simpa using h
    exact ⟨0,mem_feasible.mpr (by simp [width,area,hs])⟩
  | succ a ih =>
    let d : Fin (k+1) := ⟨min k s,by omega⟩
    have bound : s-d.val ≤ a*k := by dsimp [d];rw [Nat.succ_mul] at h;omega
    obtain ⟨c,hc⟩ := ih bound
    obtain ⟨hw,ha⟩ := mem_feasible.mp hc
    refine ⟨c+oneSlot d 1,mem_feasible.mpr ?_⟩
    simp only [width_add,area_add,width_slot,area_slot,hw,ha,mul_one]
    exact ⟨True.intro,Nat.sub_add_cancel (by change min k s ≤ s;exact min_le_right _ _)⟩

theorem no_three {k} {c : Columns k} (uc : uniqueSubcolumns c)
    {i j l : Fin (k+1)} (h₁ : i<j) (h₂ : j<l) (hi : i∈large c) (hj : j∈large c) (hl : l∈large c) : False := by
  have ik : k ≤ c i := (mem_filter.mp hi).2
  have jk : k ≤ c j := (mem_filter.mp hj).2
  have lk : k ≤ c l := (mem_filter.mp hl).2
  let u := oneSlot j (l.val-i.val)
  let v := oneSlot i (l.val-j.val)+oneSlot l (j.val-i.val)
  have il := h₁.trans h₂
  have uv : u ≤ c := by intro x;dsimp [u,oneSlot];split_ifs with e <;> first | subst x;omega | omega
  have vv : v ≤ c := by
    intro x;dsimp [v,oneSlot]
    split_ifs with e f f <;> first | subst x;omega | omega
  have w : width u=width v := by simp [u,v,width_add];omega
  have A : area u=area v := by
    simp only [u,v,area_slot,area_add]
    have e₁ : i.val ≤ j.val := h₁.le
    have e₂ : j.val ≤ l.val := h₂.le
    zify [e₁,e₂,le_trans e₁ e₂]
    ring
  have e := congrFun (uc u v uv vv w A) j
  simp [u,v,oneSlot,h₁.ne,h₂.ne.symm] at e
  omega

theorem two_large {k} {c : Columns k} (uc : uniqueSubcolumns c) : (large c).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne hab with ab|ba <;> rcases lt_or_gt_of_ne had with ad|da <;>
    rcases lt_or_gt_of_ne hbd with bd|db <;>
    first | exact no_three uc ab bd ha hb hd | exact no_three uc ad db ha hd hb
          | exact no_three uc ba ad hb ha hd | exact no_three uc bd da hb hd ha
          | exact no_three uc da ab hd ha hb | exact no_three uc db ba hd hb ha

def mark {k} (s : Finset (Fin (k+1))) : Columns k := fun i => if i∈s then 1 else 0

theorem bounded_mark {k} {c : Columns k} {s : Finset (Fin (k+1))} (hs : s ⊆ used c) :
    mark s ≤ c := by
  intro i
  by_cases hi : i ∈ s
  · have e : 0 < c i := (mem_filter.mp (hs hi)).2
    simp only [mark,if_pos hi];omega
  · simp [mark,hi]

theorem mark_width {k} (s : Finset (Fin (k+1))) : width (mark s)=s.card := by simp [width,mark]

theorem mark_area {k} (s : Finset (Fin (k+1))) : area (mark s) = ∑ j ∈ s,j.val := by
  simp [area,mark,mul_ite]

theorem sparse_bound {k} {c : Columns k} (uc : uniqueSubcolumns c) :
    let r := (used c).card
    2^r ≤ (r+1)*(k*r+1) := by
  let S := used c
  let r := S.card
  let T := S.powerset
  have size (s : T) : s.val.card ≤ r := card_le_card (mem_powerset.mp s.property)
  have mass (s : T) : area (mark s.val) ≤ k*r := by
    rw [mark_area]
    calc
      _ ≤ ∑ _j ∈ s.val,k := sum_le_sum (fun j _ => Nat.le_of_lt_succ j.isLt)
      _ = s.val.card*k := by simp
      _ ≤ k*r := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (size s)
  let code (s : T) : Fin (r+1) × Fin (k*r+1) :=
    (⟨s.val.card,Nat.lt_succ_of_le (size s)⟩,⟨area (mark s.val),Nat.lt_succ_of_le (mass s)⟩)
  have inj : Function.Injective code := by
    intro x y eq
    have e₁ := congrArg (fun v : Fin (r+1)×Fin (k*r+1) => v.1.val) eq
    have e₂ := congrArg (fun v : Fin (r+1)×Fin (k*r+1) => v.2.val) eq
    have e := uc (mark x.val) (mark y.val) (bounded_mark (mem_powerset.mp x.property))
      (bounded_mark (mem_powerset.mp y.property)) (by simpa only [mark_width] using e₁) e₂
    apply Subtype.ext;ext i
    have ee := congrFun e i
    by_cases hx : i∈x.val <;> by_cases hy : i∈y.val <;> simp_all [mark]
  simpa only [T,Fintype.card_coe,card_powerset,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective code inj

theorem support_ceiling {k} {c : Columns k} (uc : uniqueSubcolumns c) :
    2^(used c).card ≤ (k+2)^3 := by
  have h : (used c).card ≤ k+1 := by simpa using card_le_univ (used c)
  apply (sparse_bound uc).trans
  calc
    _ ≤ (k+1+1)*(k*(k+1)+1) := Nat.mul_le_mul (by omega) (by gcongr)
    _ ≤ _ := by nlinarith

theorem reconstruction {k} (b : Columns k) (i j : Fin (k+1)) (ij : i<j) (x y : ℕ) :
    let c := b+oneSlot i x+oneSlot j y
    complete (width c) (area c) i j b=c := by
  dsimp only
  unfold complete
  simp only [width_add,area_add,width_slot,area_slot]
  rw [show width b+x+y-width b=x+y by omega,
      show area b+i.val*x+j.val*y-area b=i.val*x+j.val*y by omega]
  have h : i.val*x+j.val*y-i.val*(x+y)=(j.val-i.val)*y := by
    have e : i.val*x+j.val*y=i.val*(x+y)+(j.val-i.val)*y := by
      zify [show i.val ≤ j.val from ij.le]
      ring
    omega
  rw [h,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt ij)]
  simp

theorem free_pair {k} (hk : 0<k) {c : Columns k} (uc : uniqueSubcolumns c) :
    ∃ i j : Fin (k+1),i<j ∧ ∀ d ∈ large c,d=i ∨ d=j := by
  obtain ⟨T,largeT,_,ct⟩ := exists_subsuperset_card_eq (s:=large c) (t:=univ) (subset_univ _) (two_large uc)
    (by simp;omega)
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp ct
  have H (d) (hd : d∈large c) : d=i ∨ d=j := by simpa using largeT hd
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,j,h,H⟩
  · exact ⟨j,i,h,fun d hd => (H d hd).symm⟩

theorem mem_candidates {k a s} (hk : 0<k) {c : Columns k} (fc : c∈feasible k a s)
    (uc : uniqueSubcolumns c) : c∈candidates k a s := by
  obtain ⟨i,j,ij,cover⟩ := free_pair hk uc
  let b : Columns k := fun l => if l=i ∨ l=j then 0 else c l
  have hb : b ≤ c := by intro l;dsimp [b];split_ifs <;> omega
  have member : b∈bases k := by
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro l;apply mem_range.mpr
      by_cases he : l=i ∨ l=j
      · simpa [b,he] using hk
      · have hh : c l < k := by by_contra! hl;exact he (cover l (mem_filter.mpr ⟨mem_univ _,hl⟩))
        simpa [b,he] using hh
    · refine ⟨?_,fun u v hu hv => uc u v (hu.trans hb) (hv.trans hb)⟩
      apply le_trans _ (support_ceiling uc)
      apply Nat.pow_le_pow_right (by decide)
      apply card_le_card
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hl).2 : 0 < b l).trans_le (hb l)⟩
  have decomp : b+oneSlot i (c i)+oneSlot j (c j)=c := by
    funext l
    change b l+oneSlot i (c i) l + oneSlot j (c j) l=c l
    by_cases h : l=i
    · subst l;simp [b,oneSlot,ij.ne.symm]
    · by_cases h' : l=j
      · subst l;simp [b,oneSlot,ij.ne]
      · simp [b,h,h',oneSlot,Ne.symm h,Ne.symm h']
  obtain ⟨wc,ac⟩ := mem_feasible.mp fc
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij⟩,?_⟩,wc,ac⟩
  apply mem_image.mpr
  refine ⟨b,mem_filter.mpr ⟨member,by simp [b]⟩,?_⟩
  have H := reconstruction b i j ij (c i) (c j)
  simpa only [decomp,wc,ac] using H

theorem candidate_feasible {k a s} {c : Columns k} (hc : c∈candidates k a s) : c∈feasible k a s :=
  mem_feasible.mpr (mem_filter.mp hc).2

theorem contains_optimum {k a s} (hk : 0<k) (hs : s ≤ a*k) :
    ∃ c ∈ candidates k a s, optimal a s c := by
  obtain ⟨c,oc,uc⟩ := exists_distinct (feasible_nonempty hs)
  exact ⟨c,mem_candidates hk oc.1 uc,oc⟩

/-- Checking just the candidate scores suffices to certify a shape as a global
minimizer against every monotone path of the original area and dimensions. -/
theorem solver_correct {k a s} (hk : 0<k) (hs : s ≤ a*k) {c : Columns k}
    (hc : c∈candidates k a s) (best : ∀ d∈candidates k a s,ways c ≤ ways d) :
    Monotone (row c) ∧ (∀ i,row c i ≤ a) ∧ (∑ i,row c i)=s ∧
    ∀ h : Fin k → ℕ,Monotone h → (∀ i,h i ≤ a) → (∑ i,h i)=s → count (row c) ≤ count h := by
  obtain ⟨wc,ac⟩ := mem_feasible.mp (candidate_feasible hc)
  refine ⟨row_monotone c,fun i => (row_le_width c i).trans_eq wc,(row_area c).trans ac,?_⟩
  intro h hm hb ha
  obtain ⟨d,hd,od⟩ := contains_optimum hk hs
  have hf : histogram (a:=a) h ∈ feasible k a s :=
    mem_feasible.mpr ⟨hist_width h,(hist_area h hm hb).trans ha⟩
  exact (best d hd).trans (by simpa only [ways,hist_row h hm hb] using od.2 _ hf)

def bounded {k} (h : Fin k → ℕ) (t : ℕ) :=
  (paths h).filter (fun f => ∀ i,t ≤ f i)

def extendPath {k : ℕ} (x : ℕ) : (Fin k → ℕ) ↪ (Fin (k+1) → ℕ) :=
  ⟨fun f => Fin.cons (α:=fun _ : Fin (k+1) => ℕ) x f,fun _ _ e => funext (fun j => by simpa using congrFun e j.succ)⟩

theorem monotone_extend {k : ℕ} {x : ℕ} {f : Fin k → ℕ} (hf : Monotone f)
    (hx : ∀ j,x ≤ f j) : Monotone (Fin.cons x f) := by
  let g : Fin (k+1) → ℕ := Fin.cons x f
  change Monotone g
  intro i j
  refine Fin.cases (motive:=fun i => i ≤ j → g i ≤ g j) ?_ (fun a => ?_) i
  · intro _;exact Fin.cases (motive:=fun j => g 0 ≤ g j) (le_refl _) (fun b => hx b) j
  · refine Fin.cases (motive:=fun j => a.succ ≤ j → g a.succ ≤ g j) ?_ (fun b h => ?_) j
    · intro h;have := Fin.succ_pos a;omega
    · exact hf (Fin.succ_le_succ_iff.mp h)

theorem bounded_succ {k} (h : Fin (k+1) → ℕ) (t : ℕ) :
    (bounded h t).card =
      ∑ x ∈ Ico t (h 0+1), (bounded (Fin.tail h) x).card := by
  let F (x : ℕ) := (bounded (Fin.tail h) x).map (extendPath x)
  have H : bounded h t = (Ico t (h 0+1)).biUnion F := by
    ext f
    constructor
    · intro e
      obtain ⟨hf,ht⟩ := mem_filter.mp e
      obtain ⟨fm,fh⟩ := mem_paths.mp hf
      apply mem_biUnion.mpr
      refine ⟨f 0,mem_Ico.mpr ⟨ht 0,Nat.lt_succ_of_le (fh 0)⟩,mem_map.mpr ⟨Fin.tail f,?_,?_⟩⟩
      · exact mem_filter.mpr ⟨mem_paths.mpr ⟨fm.comp (fun _ _ h => Fin.succ_le_succ_iff.mpr h),
          fun j => fh j.succ⟩,fun j => fm (Fin.zero_le j.succ)⟩
      · exact Fin.cons_self_tail f
    · intro e
      obtain ⟨x,hx,hf⟩ := mem_biUnion.mp e
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hf
      obtain ⟨hh,zx⟩ := mem_filter.mp hz
      obtain ⟨zm,zh⟩ := mem_paths.mp hh
      obtain ⟨tx,xh⟩ := mem_Ico.mp hx
      apply mem_filter.mpr
      refine ⟨mem_paths.mpr ⟨monotone_extend zm zx,?_⟩,?_⟩
      · exact fun i => Fin.cases (Nat.le_of_lt_succ xh) (fun j => zh j) i
      · exact fun i => Fin.cases tx (fun j => tx.trans (zx j)) i
  rw [H,card_biUnion]
  · simp [F]
  · intro x _ y _ ne
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨u,_,rfl⟩ := mem_map.mp hf
    obtain ⟨v,_,ev⟩ := mem_map.mp hg
    exact ne ((congrFun ev 0).symm)

theorem bounded_zero (h : Fin 0 → ℕ) (t : ℕ) : (bounded h t).card=1 := by
  have e : bounded h t={fun _ => 0} := by
    ext f
    have z : f=fun _ => 0 := funext (fun i => Fin.elim0 i)
    simp [bounded,mem_paths,z,monotone_const]
  simp [e]

def value {l} (c : Fin l → ℤ) (t : ℕ) := ∑ j,c j*(t.choose j.val : ℤ)

theorem delta {l} (c : Fin l → ℤ) (t : ℕ) :
    primitive c (t+1)=primitive c t+value c t := by
  unfold primitive value
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro j _
  rw [Nat.choose_succ_succ,Nat.cast_add];ring

theorem value_sum {l} (c : Fin l → ℤ) {x y : ℕ} (h : x ≤ y) :
    (∑ t ∈ Ico x y,value c t) = primitive c y-primitive c x := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    rw [sum_Ico_succ_top h,ih,delta];ring

theorem value_succ {k} (h : Fin (k+1) → ℕ) (t : ℕ) :
    value (coeffs (k+1) h) t =
      primitive (coeffs k (Fin.tail h)) (h 0+1) - primitive (coeffs k (Fin.tail h)) t := by
  unfold value
  rw [Fin.sum_univ_succ]
  simp [coeffs,primitive,←sum_neg_distrib,sub_eq_add_neg]

/-- Integer binomial-basis evaluation for arbitrary monotone paths;
the number of terms depends only on k. -/
theorem bounded_newton {k} (h : Fin k → ℕ) (hm : Monotone h) (t : ℕ)
    (ht : ∀ i,t ≤ h i+1) : ((bounded h t).card : ℤ) = value (coeffs k h) t := by
  induction k generalizing t with
  | zero => simp [bounded_zero,coeffs,value]
  | succ k ih =>
    rw [bounded_succ,Nat.cast_sum,value_succ,←value_sum _ (ht 0)]
    apply sum_congr rfl
    intro x hx
    apply ih
    · exact hm.comp (fun _ _ e => Fin.succ_le_succ_iff.mpr e)
    · intro j
      have ex := (mem_Ico.mp hx).2
      have hh := hm (Fin.zero_le j.succ)
      change x ≤ h j.succ+1
      omega

theorem score_formula {k} (h : Fin k → ℕ) (hm : Monotone h) :
    (count h : ℤ) = coeffs k h 0 := by
  have eq : bounded h 0=paths h := by simp [bounded]
  have proof := bounded_newton h hm 0 (fun _ => Nat.zero_le _)
  rw [eq] at proof
  change ((paths h).card : ℤ) = _
  rw [proof,value,Fin.sum_univ_succ]
  simp

def conjugate {k : ℕ} (a : ℕ) (h : Fin k → ℕ) (j : Fin a) :=
  (columnHeight h j.rev).val

theorem conjugate_mono {k a} (h : Fin k → ℕ) : Monotone (conjugate a h) := by
  intro i j hij
  dsimp only [conjugate,columnHeight];apply card_le_card
  intro x hx
  have e : j.rev.val ≤ i.rev.val := Fin.rev_le_rev.mpr hij
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt e (mem_filter.mp hx).2⟩

theorem conjugate_bounded {k a} (h : Fin k → ℕ) (i : Fin a) : conjugate a h i ≤ k :=
  Nat.le_of_lt_succ (columnHeight h i.rev).isLt

theorem conjugate_order {k a} {h g : Fin k → ℕ} (hg : h ≤ g) : conjugate a h ≤ conjugate a g := by
  intro i;dsimp only [conjugate,columnHeight];apply card_le_card
  intro j hj;exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2 : _ < h j).trans_le (hg j)⟩

theorem conjugate_cell {k a} {h : Fin k → ℕ} (hm : Monotone h) (i : Fin k) (j : Fin a) :
    i.rev.val < conjugate a h j ↔ j.rev.val < h i := by
  rw [←col_cut h hm i j.rev]
  change k-(i.val+1) < (columnHeight h j.rev).val ↔ _
  omega

theorem conjugate_twice {k a} (h : Fin k → ℕ) (hm : Monotone h) (hb : ∀ i,h i ≤ a) :
    conjugate k (conjugate a h)=h := by
  funext i
  change (univ.filter (fun j : Fin a => i.rev.val < conjugate a h j)).card=h i
  have eq : (univ.filter (fun j : Fin a => i.rev.val < conjugate a h j))=
      univ.filter (fun j : Fin a => j.rev.val<h i) := filter_congr (fun j _ => conjugate_cell hm i j)
  rw [eq,card_filter]
  have reidx := Equiv.sum_comp (Fin.revPerm (n:=a)) (fun j => if j.val<h i then (1:ℕ) else 0)
  rw [show (∑ j : Fin a,if j.rev.val<h i then (1:ℕ) else 0) = ∑ j : Fin a,if j.val<h i then 1 else 0 from reidx]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<h i then 1 else 0),sum_boole]
  have e : (range a).filter (fun j => j<h i) = range (h i) := by ext j;simp;have := hb i;omega
  rw [e,card_range];rfl

theorem conjugate_count {k a} (h : Fin k → ℕ) (hm : Monotone h) (hb : ∀ i,h i ≤ a) :
    count (conjugate a h) = count h := by
  let e : (paths h) ≃ (paths (conjugate a h)) := {
    toFun := fun f => ⟨conjugate a f.val,mem_paths.mpr ⟨conjugate_mono _,conjugate_order (mem_paths.mp f.property).2⟩⟩
    invFun := fun g => ⟨conjugate k g.val,mem_paths.mpr ⟨conjugate_mono _,by
      have H := conjugate_order (a:=k) (mem_paths.mp g.property).2
      simpa only [conjugate_twice h hm hb] using H⟩⟩
    left_inv := fun f => Subtype.ext (conjugate_twice f.val (mem_paths.mp f.property).1
      (fun i => ((mem_paths.mp f.property).2 i).trans (hb i)))
    right_inv := fun g => Subtype.ext (conjugate_twice g.val (mem_paths.mp g.property).1
      (fun i => ((mem_paths.mp g.property).2 i).trans (conjugate_bounded h i)))
  }
  simpa only [count,Fintype.card_coe] using (Fintype.card_congr e).symm

theorem conjugate_area {k a} (h : Fin k → ℕ) (hm : Monotone h) (hb : ∀ i,h i ≤ a) :
    ∑ j,conjugate a h j = ∑ i,h i := by
  have e := Equiv.sum_comp (Fin.revPerm (n:=a)) (fun j => (columnHeight h j).val)
  change (∑ j : Fin a,(columnHeight h j.rev).val)=_
  change (∑ j : Fin a,(columnHeight h j.rev).val)=∑ j : Fin a,(columnHeight h j).val at e
  rw [e,←hist_area (a:=a) h hm hb]
  unfold area histogram
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  simp [mul_ite]

def quadratic (s x : ℤ) := (x+1)*(2*s+2-3*x)

def left (a s : ℕ) := s-a

def right (s : ℕ) := s/2

def firstHeight (a s : ℕ) :=
  if 3*(left a s+right s)+1 ≤ 2*s then left a s else right s

theorem pair_score (x y : ℕ) (xy : x ≤ y) :
    2*(count ![x,y] : ℤ) = quadratic (x+y) x := by
  have hm : Monotone ![x,y] := Fin.monotone_iff_le_succ.mpr (by intro i;fin_cases i;exact xy)
  rw [score_formula _ hm]
  have e : (x+1)*x=(x+1).choose 2*2 := by simpa using Nat.add_one_mul_choose_eq x 1
  have ee : ((x:ℤ)+1)*x=((x+1).choose 2:ℤ)*2 := by exact_mod_cast e
  simp [coeffs,primitive,Fin.sum_univ_two,Fin.tail,quadratic,Nat.choose_one_right]
  linarith

theorem quad_delta (s x y : ℤ) : quadratic s y-quadratic s x=(y-x)*(2*s-1-3*(x+y)) := by unfold quadratic;ring

theorem quadratic_min {s l u x : ℤ} (lx : l ≤ x) (xu : x ≤ u) :
    quadratic s (if 3*(l+u)+1 ≤ 2*s then l else u) ≤ quadratic s x := by
  split_ifs with h
  · apply sub_nonneg.mp
    rw [quad_delta]
    exact mul_nonneg (by omega) (by omega)
  · apply sub_nonneg.mp
    rw [quad_delta]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Closed-form minimizer in two rows, including all endpoint and tie cases. -/
theorem two_row_minimum {a s : ℕ} (hs : s ≤ 2*a) :
    let t := firstHeight a s
    t ≤ s-t ∧ s-t ≤ a ∧ t+(s-t)=s ∧
    ∀ h : Fin 2 → ℕ, Monotone h → (∀ i,h i ≤ a) → (∑ i,h i)=s →
      count ![t,s-t] ≤ count h := by
  let t := firstHeight a s
  have range : s-a ≤ t ∧ t ≤ s/2 := by
    by_cases test : 3*(s-a+s/2)+1 ≤ 2*s <;> simp [t,firstHeight,left,right,test] <;> omega
  have tq : t ≤ s-t := by omega
  refine ⟨tq,by omega,by omega,?_⟩
  intro h hm hb sumh
  have e : h=![h 0,h 1] := by ext i;fin_cases i <;> rfl
  have xy : h 0 ≤ h 1 := hm (by decide : (0:Fin 2) ≤ 1)
  rw [Fin.sum_univ_two] at sumh
  have hx₁ : s-a ≤ h 0 := by have := hb 1;omega
  have hx₂ : h 0 ≤ s/2 := by omega
  have q := quadratic_min (s:=(s:ℤ)) (show ((s-a:ℕ):ℤ) ≤ (h 0:ℤ) by exact_mod_cast hx₁)
    (show (h 0:ℤ) ≤ ((s/2:ℕ):ℤ) by exact_mod_cast hx₂)
  have tc : (t:ℤ) = (if 3*(((s-a:ℕ):ℤ)+((s/2:ℕ):ℤ))+1 ≤ 2*(s:ℤ) then ((s-a:ℕ):ℤ) else ((s/2:ℕ):ℤ)) := by
    unfold t firstHeight left right;split_ifs <;> omega
  rw [←tc] at q
  have q₁ := pair_score t (s-t) tq
  have q₂ := pair_score (h 0) (h 1) xy
  have sumt : (t:ℤ)+((s-t:ℕ):ℤ)=(s:ℤ) := by exact_mod_cast show t+(s-t)=s by omega
  have sumh' : (h 0:ℤ)+(h 1:ℤ)=(s:ℤ) := by exact_mod_cast sumh
  rw [sumt] at q₁
  rw [sumh'] at q₂
  change count ![t,s-t] ≤ count h
  conv_rhs => rw [e]
  exact_mod_cast (show (count ![t,s-t] : ℤ) ≤ (count ![h 0,h 1] : ℤ) by linarith)

theorem exact_search (k a s : ℕ) (hk : 0<k) (hs : s ≤ a*k) :
    (candidates k a s).Nonempty ∧
    ∀ c ∈ candidates k a s, (∀ b ∈ candidates k a s,coeffs k (row c) 0 ≤ coeffs k (row b) 0) →
    Monotone (row c) ∧ (∀ i,row c i ≤ a) ∧ (∑ i,row c i)=s ∧
      ∀ h : Fin k → ℕ,Monotone h → (∀ i,h i ≤ a) → (∑ i,h i)=s → count (row c) ≤ count h := by
  obtain ⟨z,hz,_⟩ := contains_optimum hk hs
  refine ⟨⟨z,hz⟩,?_⟩
  intro c hc best
  apply solver_correct hk hs hc
  intro b hb
  have h := best b hb
  rw [←score_formula _ (row_monotone c),←score_formula _ (row_monotone b)] at h
  exact_mod_cast h

end
end OMA.S_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := OMA.S_mo_331279.exact_search
