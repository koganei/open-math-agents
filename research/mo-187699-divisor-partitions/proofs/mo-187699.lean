import OMAStatements.S_mo_187699
import Mathlib

/-! Deleting the ones identifies divisor partitions with integer points of a
weighted simplex. A uniformly subpolynomial reciprocal divisor moment controls
the exceptional denominations when the dimension tends to infinity. -/
namespace OMA.S_mo_187699
open Finset Filter
open scoped Topology
noncomputable section

def bags (S : Finset ℕ) (m : ℕ) : Finset (Multiset ℕ) :=
  (((range (m+1)).sigma (fun j => (univ : Finset (Nat.Partition j)))).image
    (fun j => j.2.parts)).filter (fun v => ∀ d ∈ v, d ∈ S)

theorem mem_bags {S : Finset ℕ} {m : ℕ} {v : Multiset ℕ} :
    v ∈ bags S m ↔ v.sum ≤ m ∧ (∀ d ∈ v, 0 < d) ∧ (∀ d ∈ v, d ∈ S) := by
  rw [bags,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨⟨j,p⟩,inR,rfl⟩,allow⟩
    exact ⟨by rw [p.parts_sum]; simpa using (Finset.mem_sigma.mp inR).1,fun d h => p.parts_pos h,allow⟩
  · rintro ⟨bound,pos,allow⟩
    let p : Nat.Partition v.sum := ⟨v,fun {d} hd => pos d hd,rfl⟩
    exact ⟨⟨⟨v.sum,p⟩,by simpa using bound,rfl⟩,allow⟩

@[simp] theorem empty_weights (m : ℕ) : bags ∅ m={0} := by
  ext v
  simp only [mem_bags,mem_singleton]
  constructor
  · rintro ⟨_,_,h⟩
    exact Multiset.eq_zero_of_forall_notMem fun x hx => Finset.notMem_empty x (h x hx)
  · rintro rfl
    simp

@[simp] theorem zero_budget (S : Finset ℕ) : bags S 0={0} := by
  ext v
  simp only [mem_bags,mem_singleton]
  constructor
  · rintro ⟨h,pos,_⟩
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have := Multiset.le_sum_of_mem hx
    have := pos x hx
    omega
  · rintro rfl
    simp

theorem peel (v : Multiset ℕ) (d : ℕ) :
    Multiset.replicate (v.count d) d + v.filter (· ≠ d)=v := by
  have h := Multiset.filter_add_not (· = d) v
  simpa only [Multiset.filter_eq'] using h

theorem bag_insert {d m : ℕ} {S : Finset ℕ} (hd : 0<d) (fresh : d∉S) :
    (bags (insert d S) m).card=∑ i ∈ range (m/d+1),(bags S (m-d*i)).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => Multiset.replicate p.1 d+p.2)
  · rintro ⟨i,v⟩ h
    obtain ⟨hi,hv⟩ := mem_sigma.mp h
    obtain ⟨hv,pos,sub⟩ := mem_bags.mp hv
    dsimp only at hi hv pos sub ⊢
    have fits : d*i ≤ m := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (by simpa using hi)
    apply mem_bags.mpr
    refine ⟨by simpa [Multiset.sum_add,Nat.mul_comm] using (show i*d+v.sum ≤ m by rw [Nat.mul_comm i d]; omega),?_,?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · exact (Multiset.eq_of_mem_replicate h) ▸ hd
      · exact pos x h
    · intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · exact mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate h))
      · exact mem_insert_of_mem (sub x h)
  · rintro ⟨i,v⟩ hv ⟨j,w⟩ hw eq
    have absent {z : Multiset ℕ} {a : ℕ} (h : z∈bags S a) : z.count d=0 :=
      Multiset.count_eq_zero.mpr fun dz => fresh ((mem_bags.mp h).2.2 d dz)
    have he := congrArg (Multiset.count d) eq
    simp [absent (mem_sigma.mp hv).2,absent (mem_sigma.mp hw).2] at he
    subst j
    have : v=w := add_left_cancel eq
    subst w
    rfl
  · intro v hv
    obtain ⟨hb,pos,sub⟩ := mem_bags.mp hv
    let i := v.count d
    let w := v.filter (· ≠ d)
    have eq : Multiset.replicate i d+w=v := peel v d
    have sm := congrArg Multiset.sum eq
    change (Multiset.replicate i d+w).sum=v.sum at sm
    simp [Multiset.sum_add] at sm
    have hfit : i*d ≤ m := by omega
    refine ⟨⟨i,w⟩,mem_sigma.mpr ⟨by simpa using (Nat.le_div_iff_mul_le hd).mpr hfit,mem_bags.mpr ⟨?_,?_,?_⟩⟩,eq⟩
    · change w.sum ≤ m-d*i; rw [mul_comm]; omega
    · intro x h; exact pos x (Multiset.mem_filter.mp h).1
    · intro x h; exact (mem_insert.mp (sub x (Multiset.mem_filter.mp h).1)).resolve_left (Multiset.mem_filter.mp h).2

theorem one_sum {n : ℕ} (p : n.Partition) :
    p.parts.count 1+(p.parts.filter (· ≠ 1)).sum=n := by
  calc
    _ = (Multiset.replicate (p.parts.count 1) 1 + p.parts.filter (· ≠ 1)).sum := by simp [Multiset.sum_add]
    _ = n := by rw [peel,p.parts_sum]

theorem no_ones (n : ℕ) (hp : 0<n) : number n=(bags (n.divisors.erase 1) n).card := by
  unfold number
  apply card_bij (fun (p : n.Partition) _ => p.parts.filter (· ≠ 1))
  · intro p h
    obtain ⟨_,ok⟩ := mem_filter.mp h
    apply mem_bags.mpr
    refine ⟨?_,fun x hx => p.parts_pos (Multiset.mem_filter.mp hx).1,?_⟩
    · exact (Nat.le_add_left _ _).trans (one_sum p).le
    · intro x hx
      obtain ⟨orig,ne⟩ := Multiset.mem_filter.mp hx
      exact mem_erase.mpr ⟨ne,Nat.mem_divisors.mpr ⟨ok x orig,hp.ne'⟩⟩
  · intro p _ q _ h
    have ep := peel p.parts 1
    have eq := peel q.parts 1
    have sp := one_sum p
    have sq := one_sum q
    rw [h] at sp ep
    have ct := Nat.add_right_cancel (sp.trans sq.symm)
    apply Nat.Partition.ext
    rw [← ep,ct,eq]
  · intro v hv
    obtain ⟨hb,pos,allow⟩ := mem_bags.mp hv
    let a := n-v.sum
    let u := Multiset.replicate a 1+v
    have us : u.sum=n := by simp [u,Multiset.sum_add,a]; omega
    let p : n.Partition := ⟨u,by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx|hx
      · rw [Multiset.eq_of_mem_replicate hx]; decide
      · exact pos x hx,us⟩
    refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx|hx
      · simp [Multiset.eq_of_mem_replicate hx]
      · exact (Nat.mem_divisors.mp (mem_erase.mp (allow x hx)).2).1
    · change (Multiset.replicate a 1+v).filter (· ≠ 1)=v
      have z : (Multiset.replicate a 1).filter (· ≠ 1)=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        exact (Multiset.mem_filter.mp hx).2 (Multiset.eq_of_mem_replicate (Multiset.mem_filter.mp hx).1)
      rw [Multiset.filter_add,z,zero_add]
      exact Multiset.filter_eq_self.mpr fun x hx => (mem_erase.mp (allow x hx)).1

theorem count_eq (n : ℕ) (hn : 1<n) : number n=(bags (inner n) n).card+1 := by
  rw [no_ones n (by omega)]
  have yes : n∈n.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
  have back : insert n (inner n)=n.divisors.erase 1 := insert_erase yes
  rw [← back,bag_insert (S := inner n) (d := n) (by omega) (notMem_erase _ _),Nat.div_self (by omega)]
  simp [Finset.sum_range_succ]

theorem ways_eq (ws : List ℕ) (nd : ws.Nodup) (pos : ∀ d∈ws,0<d) (m : ℕ) :
    ways ws m=(bags ws.toFinset m).card := by
  induction ws generalizing m with
  | nil => simp [ways]
  | cons d ds ih =>
    rw [List.nodup_cons] at nd
    rw [ways,List.toFinset_cons,bag_insert (pos d (by simp)) (by simpa using nd.1)]
    exact sum_congr rfl fun i _ => ih nd.2 (fun x hx => pos x (List.mem_cons_of_mem _ hx)) _

theorem exact_count (n : ℕ) (hn : 1<n) : number n=ways (inner n).toList n+1 := by
  rw [ways_eq _ (Finset.nodup_toList _) (fun d hd => ?_),Finset.toList_toFinset,count_eq n hn]
  have mem := mem_erase.mp (mem_erase.mp (Finset.mem_toList.mp hd)).2
  exact Nat.pos_of_mem_divisors mem.2

theorem power_step (x h r : ℕ) :
    x^(r+1)+(r+1)*h*x^r ≤ (x+h)^(r+1) ∧
    (x+h)^(r+1) ≤ x^(r+1)+(r+1)*h*(x+h)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · have a := Nat.mul_le_mul_right (x+h) ih.1
      simp only [pow_succ] at a ⊢
      nlinarith only [a,Nat.zero_le ((r+1)*h*h*x^r)]
    · have a := Nat.mul_le_mul_right x ih.2
      have b := Nat.mul_le_mul_left ((r+1)*h*(x+h)^r) (show x ≤ x+h by omega)
      simp only [pow_succ] at a ⊢
      nlinarith only [a,b]

theorem ways_low {d : ℕ} (ws : List ℕ) {m : ℕ} (hm : m<d) : ways (d::ws) m=ways ws m := by
  simp [ways,Nat.div_eq_of_lt hm]

theorem ways_high {d : ℕ} (ws : List ℕ) {m : ℕ} (hd : 0<d) (dm : d ≤ m) :
    ways (d::ws) m=ways ws m+ways (d::ws) (m-d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le dm
  have div : (d+a)/d=a/d+1 := by rw [Nat.add_comm,Nat.add_div_right a hd]
  simp only [ways,div,Nat.add_sub_cancel_left]
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ]
  congr 1
  omega

/-- Integer point count for an axis-aligned rational simplex, with all weights positive. -/
theorem simplex (ws : List ℕ) (pos : ∀ d∈ws,0<d) (m : ℕ) :
    m^ws.length ≤ ways ws m*ws.length.factorial*ws.prod ∧
    ways ws m*ws.length.factorial*ws.prod ≤ (m+ws.sum)^ws.length := by
  induction ws generalizing m with
  | nil => simp [ways]
  | cons d ws ih =>
    let r := ws.length
    let C := r.factorial*ws.prod
    have hd := pos d (by simp)
    have tail := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    change m^(r+1) ≤ ways (d::ws) m*(r+1).factorial*(d*ws.prod) ∧ _
    simp only [List.length_cons,List.sum_cons]
    suffices bound : ∀ m, m^(r+1) ≤ (r+1)*d*(ways (d::ws) m*C) ∧
        (r+1)*d*(ways (d::ws) m*C) ≤ (m+(d+ws.sum))^(r+1) by
      have q := bound m
      dsimp only [C,r] at q ⊢
      simpa only [Nat.factorial_succ,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using q
    intro z
    induction z using Nat.strong_induction_on with
    | h m rec =>
      have tw : m^r ≤ ways ws m*C ∧ ways ws m*C ≤ (m+ws.sum)^r := by
        simpa only [C,r,mul_assoc] using tail m
      have small := Nat.mul_le_mul_left ((r+1)*d) tw.1
      have big := Nat.mul_le_mul_left ((r+1)*d) tw.2
      have up := (power_step (m+ws.sum) d r).1
      by_cases dm : d ≤ m
      · have past := rec (m-d) (by omega)
        have lo := (power_step (m-d) d r).2
        rw [Nat.sub_add_cancel dm] at lo
        have pt : m-d+(d+ws.sum)=m+ws.sum := by omega
        rw [pt] at past
        rw [ways_high ws hd dm]
        have eq : m+(d+ws.sum)=(m+ws.sum)+d := by omega
        rw [eq]
        constructor <;> nlinarith only [lo,small,big,up,past.1,past.2]
      · rw [ways_low ws (by omega)]
        have z : m ≤ (r+1)*d := by nlinarith only [show m<d by omega,Nat.zero_le (r*d)]
        have ml := Nat.mul_le_mul_right (m^r) z
        have eq : m+(d+ws.sum)=(m+ws.sum)+d := by omega
        rw [eq]
        constructor
        · rw [pow_succ]; nlinarith only [ml,small]
        · nlinarith only [up,big,Nat.zero_le ((m+ws.sum)^(r+1))]

theorem geom_bound (x : ℝ) (hp : 0<x) (k : ℕ) :
    ∑ i ∈ range k, Real.exp (-x)^i ≤ 1+1/x := by
  have ex : Real.exp (-x)*(1+x) ≤ 1 := by
    have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at q
    linarith only [q]
  have step : Real.exp (-x)*(1+1/x)+1 ≤ 1+1/x := by
    field_simp
    linarith only [ex]
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ',pow_zero,← mul_sum]
    have u := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-x)).le
    linarith only [u,step]

noncomputable def envelope (ws : List ℕ) (t : ℝ) :=
  (ws.map fun (d : ℕ) => 1+1/(t*(d:ℝ))).prod

theorem envelope_pos (ws : List ℕ) {t : ℝ} (ht : 0<t) : 0<envelope ws t := by
  induction ws with
  | nil => simp [envelope]
  | cons d ws ih =>
    change 0<(1+1/(t*d))*envelope ws t
    positivity

theorem exp_bound (ws : List ℕ) (pos : ∀ d∈ws,0<d) (m : ℕ) (t : ℝ) (ht : 0<t) :
    (ways ws m : ℝ) ≤ Real.exp (t*m)*envelope ws t := by
  induction ws generalizing m with
  | nil => simpa [ways,envelope] using (Real.one_le_exp (by positivity : 0 ≤ t*m))
  | cons d ws ih =>
    have hd := pos d (by simp)
    have x : 0<t*d := by positivity
    let K := Real.exp (t*m)*envelope ws t
    have K0 : 0 ≤ K := (mul_pos (Real.exp_pos _) (envelope_pos ws ht)).le
    have point (i : ℕ) (hi : i∈range (m/d+1)) : (ways ws (m-d*i) : ℝ) ≤ K*Real.exp (-(t*d))^i := by
      have fit : d*i ≤ m := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (by simpa using hi)
      have same : t*(↑(m-d*i):ℝ)=t*m+(i:ℝ)*(-(t*d)) := by rw [Nat.cast_sub fit]; push_cast; ring
      have h := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha)) (m-d*i)
      rw [same,Real.exp_add,Real.exp_nat_mul] at h
      dsimp only [K]
      linarith only [h]
    have bound := Finset.sum_le_sum point
    rw [← mul_sum] at bound
    have z := bound.trans (mul_le_mul_of_nonneg_left (geom_bound (t*d) x _) K0)
    change (↑(∑ i ∈ range (m/d+1),ways ws (m-d*i)):ℝ) ≤ Real.exp (t*m)*((1+1/(t*d))*envelope ws t)
    push_cast
    dsimp only [K] at z
    linarith only [z]

theorem inner_allow {n d : ℕ} (hd : d∈inner n) : d∈n.divisors :=
  (mem_erase.mp (mem_erase.mp hd).2).2

theorem split_sum {n : ℕ} (hn : 1<n) (f : ℕ → ℝ) :
    (∑ d ∈ inner n,f d)+f n+f 1=∑ d ∈ n.divisors,f d := by
  unfold inner
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨by omega,Nat.mem_divisors_self n (by omega)⟩),
    sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega))]

theorem rank_card {n : ℕ} (hn : 1<n) : rank n+2=n.divisors.card := by
  have s := split_sum hn (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at s
  unfold rank
  exact_mod_cast (by linarith only [s] : ((inner n).card:ℝ)+2=n.divisors.card)

theorem dual_sum {n : ℕ} (hn : 1<n) (f : ℕ → ℝ) :
    (∑ d ∈ inner n,f (n/d))=∑ d ∈ inner n,f d := by
  have h := split_sum hn (fun d => f (n/d))
  rw [Nat.sum_div_divisors,Nat.div_self (by omega),Nat.div_one] at h
  linarith only [h,split_sum hn f]

theorem inner_logs {n : ℕ} (hn : 1<n) :
    (∑ d ∈ inner n,Real.log d)=(rank n:ℝ)/2*Real.log n := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dual := dual_sum hn (fun d => Real.log d)
  have eq : (∑ d ∈ inner n,Real.log (↑(n/d):ℝ))=∑ d ∈ inner n,(Real.log n-Real.log d) := by
    apply sum_congr rfl
    intro d hd
    have h := inner_allow hd
    have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors h
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors h) (by positivity : (d:ℝ)≠0),Real.log_div np.ne' dp.ne']
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul] at dual
  change _=(↑(inner n).card:ℝ)/2*Real.log n
  linarith only [dual]

theorem core_ways {n : ℕ} (hn : 1<n) : core n=ways (inner n).toList n := by
  simp [core,exact_count n hn]

theorem core_pos {n : ℕ} (hn : 1<n) : 0<core n := by
  rw [core,count_eq n hn,Nat.add_sub_cancel]
  exact card_pos.mpr ⟨0,mem_bags.mpr (by simp)⟩

theorem excess_nonneg {n : ℕ} (hn : 1<n) : 0 ≤ excess n := by
  have pos (d : ℕ) (hd : d∈(inner n).toList) : 0<d := Nat.pos_of_mem_divisors (inner_allow (mem_toList.mp hd))
  have low := (simplex (inner n).toList pos n).1
  rw [← core_ways hn,Finset.length_toList,Finset.prod_toList] at low
  change n^rank n ≤ core n*(rank n).factorial*∏ d ∈ inner n,d at low
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have cp : (0:ℝ)<core n := by exact_mod_cast core_pos hn
  have px : (0:ℝ)<∏ d ∈ inner n,(d:ℝ) := prod_pos fun d h => by exact_mod_cast Nat.pos_of_mem_divisors (inner_allow h)
  have logb := Real.log_le_log (pow_pos np (rank n))
    (by rw [← Nat.cast_prod]; exact_mod_cast low : (n:ℝ)^rank n ≤ (core n:ℝ)*(rank n).factorial*∏ d ∈ inner n,(d:ℝ))
  rw [Real.log_pow,Real.log_mul (by positivity) px.ne',Real.log_mul cp.ne' (by positivity),
    Real.log_prod (fun d h => by exact_mod_cast (Nat.pos_of_mem_divisors (inner_allow h)).ne'),inner_logs hn] at logb
  unfold excess
  linarith only [logb]

theorem excess_upper {n : ℕ} (hn : 1<n) (hr : 0<rank n) :
    excess n ≤ (rank n:ℝ)+Real.log (rank n).factorial-(rank n:ℝ)*Real.log (rank n)+
      ∑ d ∈ inner n,Real.log (1+(rank n:ℝ)/d) := by
  let r := rank n
  let t := (r:ℝ)/n
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have tp : 0<t := div_pos rp np
  have pos (d : ℕ) (hd : d∈(inner n).toList) : 0<d := Nat.pos_of_mem_divisors (inner_allow (mem_toList.mp hd))
  have z := exp_bound (inner n).toList pos n t tp
  rw [← core_ways hn] at z
  have cp : (0:ℝ)<core n := by exact_mod_cast core_pos hn
  have u := Real.log_le_log cp z
  rw [Real.log_mul (Real.exp_pos _).ne' (envelope_pos _ tp).ne',Real.log_exp,envelope,Finset.prod_map_toList,
      Real.log_prod (fun d _ => by positivity)] at u
  have eq (d : ℕ) (hd : d∈inner n) :
      Real.log (1+1/(t*d))=Real.log n-Real.log r-Real.log d+Real.log (1+(r:ℝ)/(↑(n/d):ℝ)) := by
    have dv := inner_allow hd
    have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors dv
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors dv) dp.ne']
    have p : 1+1/(t*d)=((n:ℝ)/r/d)*(1+(r:ℝ)/((n:ℝ)/d)) := by dsimp [t]; field_simp; ring
    rw [p,Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) dp.ne',Real.log_div np.ne' rp.ne']
  have su := sum_congr rfl eq
  rw [su,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,inner_logs hn,dual_sum hn (fun (d : ℕ) => Real.log (1+(r:ℝ)/d))] at u
  have e : t*n=(r:ℝ) := div_mul_cancel₀ _ np.ne'
  rw [e] at u
  unfold excess
  change _ ≤ (r:ℝ)+Real.log r.factorial-r*Real.log r+_
  change Real.log (core n) ≤ (r:ℝ)+(r*(Real.log n-Real.log r)-(r:ℝ)/2*Real.log n+_) at u
  dsimp only [r] at *
  linarith only [u]

def negMoment (s : ℝ) (n : ℕ) := ∑ d ∈ n.divisors,(d:ℝ)^(-s)

theorem moment_mul (s : ℝ) {a b : ℕ} (cop : a.Coprime b) :
    negMoment s (a*b)=negMoment s a*negMoment s b := by
  unfold negMoment
  have image : (a*b).divisors=(a.divisors ×ˢ b.divisors).image (fun z => z.1*z.2) := by
    rw [Nat.divisors_mul,Finset.mul_def]
  rw [image,Finset.sum_image cop.mul_injOn_divisors,Finset.sum_product]
  simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← mul_sum,← sum_mul]

theorem prime_moment (s : ℝ) (hs : 0<s) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    negMoment s (p^k) ≤ 1+1/(s*Real.log p) := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have lp : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have R := geom_bound (s*Real.log p) (mul_pos hs lp) (k+1)
  rw [negMoment,Nat.sum_divisors_prime_pow hp]
  apply le_trans _ R
  apply sum_le_sum
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul pp.le,Real.rpow_def_of_pos pp,← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  ring

def smallKeys (M n : ℕ) := n.primeFactors.filter (·<M)

theorem small_mul (M : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    (smallKeys M (a*b)).card=(smallKeys M a).card+(smallKeys M b).card := by
  unfold smallKeys
  rw [Nat.primeFactors_mul ha.ne' hb.ne',filter_union,card_union_of_disjoint]
  exact cop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)

theorem prime_threshold (s e : ℝ) (hs : 0<s) (he : 0<e) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 1+1/(s*Real.log p) ≤ (2:ℝ)^e := by
  have two := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) he
  let Z := (2:ℝ)^e-1
  have Zp : 0<Z := by dsimp only [Z]; linarith only [two]
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (1/(s*Z)))
  refine ⟨M,fun p pm => ?_⟩
  have ep : Real.exp (1/(s*Z)) < p := hM.trans_le (by exact_mod_cast pm)
  have pp := (Real.exp_pos _).trans ep
  have logp := (Real.lt_log_iff_exp_lt pp).mpr ep
  have h := (div_lt_iff₀ (mul_pos hs Zp)).mp logp
  have L : 0<Real.log p := (by positivity : (0:ℝ)<1/(s*Z)).trans logp
  have fr : 1/(s*Real.log p) ≤ Z := (div_le_iff₀ (mul_pos hs L)).mpr (by linarith only [h])
  dsimp only [Z] at fr
  linarith only [fr]

theorem moment_small (s e : ℝ) (hs : 0<s) (he : 0<e) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, negMoment s n ≤ C*(n.divisors.card:ℝ)^e := by
  obtain ⟨M,lim⟩ := prime_threshold s e hs he
  let B := 1+1/(s*Real.log 2)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have B1 : (1:ℝ) ≤ B := by dsimp [B]; linarith only [one_div_pos.mpr (mul_pos hs lp)]
  have B0 : 0<B := zero_lt_one.trans_le B1
  have localBound (n : ℕ) : negMoment s n ≤ B^(smallKeys M n).card*(n.divisors.card:ℝ)^e := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp [negMoment,Real.zero_rpow he.ne']
    | prime_pow p k hp =>
      by_cases kz : k=0
      · subst k; simp [negMoment,smallKeys]
      have tau : (p^k).divisors.card=k+1 := by simp [Nat.divisors_prime_pow hp]
      have kp : (2:ℝ) ≤ (↑(k+1):ℝ) := by exact_mod_cast (show 2≤k+1 by omega)
      have high := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) kp he.le
      have one : (1:ℝ) ≤ (↑(k+1):ℝ)^e := (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) he).le.trans high
      rw [tau]
      by_cases h : p<M
      · have v : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
        have U : 1/(s*Real.log p) ≤ 1/(s*Real.log 2) := one_div_le_one_div_of_le (mul_pos hs lp) (mul_le_mul_of_nonneg_left v hs.le)
        have paid := mul_le_mul_of_nonneg_left one B0.le
        simp only [smallKeys,Nat.primeFactors_prime_pow kz hp,Finset.filter_singleton,h,if_true,card_singleton,pow_one]
        have z := prime_moment s hs hp k
        dsimp only [B] at *
        linarith only [U,z,paid]
      · have z := (prime_moment s hs hp k).trans ((lim p (by omega)).trans high)
        simpa only [smallKeys,Nat.primeFactors_prime_pow kz hp,Finset.filter_singleton,h,if_false,card_empty,pow_zero,one_mul] using z
    | coprime a b ha hb cop ia ib =>
      rw [moment_mul s cop,small_mul M (by omega) (by omega) cop,cop.card_divisors_mul,Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),pow_add]
      have mn : 0 ≤ negMoment s b := sum_nonneg fun d _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have bound := mul_le_mul ia ib mn (by positivity)
      linarith only [bound]
  refine ⟨B^M,pow_pos B0 _,fun n => (localBound n).trans ?_⟩
  have keys : smallKeys M n ⊆ range M := fun d hd => mem_range.mpr (mem_filter.mp hd).2
  have size : (smallKeys M n).card ≤ M := by simpa using card_le_card keys
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ B1 size) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem log_one (x s : ℝ) (hx : 0≤x) (hs : 0<s) (small : s ≤ 1) :
    Real.log (1+x) ≤ (2/s)*x^s := by
  by_cases h : x ≤ 1
  · have a := Real.log_le_sub_one_of_pos (by linarith : 0<1+x)
    have b := Real.self_le_rpow_of_le_one hx h small
    have u : 1 ≤ 2/s := (le_div_iff₀ hs).mpr (by linarith)
    have w := mul_le_mul_of_nonneg_right u (Real.rpow_nonneg hx s)
    linarith only [a,b,w]
  · have X : 0 < 1+x := by linarith
    have le := Real.log_le_log X (by linarith : 1+x ≤ 2*x)
    have upper := Real.log_le_rpow_div (by positivity : 0 ≤ 2*x) hs
    rw [Real.mul_rpow (by norm_num) hx] at upper
    have two := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) small
    rw [Real.rpow_one] at two
    have z := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right two (Real.rpow_nonneg hx s)) hs.le)
    simpa only [div_mul_eq_mul_div] using le.trans (upper.trans z)

theorem stirling_upper {r : ℕ} (hr : 0<r) :
    (r:ℝ)+Real.log r.factorial-r*Real.log r ≤ 1+Real.log r := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have ant := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change Real.log (Stirling.stirlingSeq (k+1)) ≤ Real.log (Stirling.stirlingSeq 1) at ant
  change r=k+1 at eq
  rw [← eq,Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula] at ant
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  simp [Real.log_mul (by norm_num : (2:ℝ)≠0) rp.ne',Real.log_div rp.ne' (Real.exp_pos 1).ne',Real.log_exp] at ant
  have lr := Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ r)
  linarith only [ant,lr]

theorem uniform_log (e : ℝ) (he : 0<e) :
    ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, 1<n → 0 ≤ excess n ∧ excess n ≤ K*(n.divisors.card:ℝ)^e := by
  let s := min (e/2) 1
  have sp : 0<s := lt_min (by positivity) (by norm_num)
  have se : s+s ≤ e := by linarith only [min_le_left (e/2) 1]
  have s1 : s ≤ 1 := min_le_right _ _
  obtain ⟨C,Cp,M⟩ := moment_small s s sp sp
  refine ⟨1+1/e+(2/s)*C,by positivity,fun n hn => ⟨excess_nonneg hn,?_⟩⟩
  let r := rank n
  let T := n.divisors.card
  have size := rank_card hn
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by dsimp [T]; omega)
  have rt : (r:ℝ) ≤ T := by exact_mod_cast (show r ≤ T by dsimp [r,T]; omega)
  have Tp : 0<(T:ℝ) := zero_lt_one.trans_le ht
  have U := Real.one_le_rpow ht he.le
  by_cases rz : r=0
  · have empty : inner n=∅ := card_eq_zero.mp rz
    have c : core n=1 := by rw [core_ways hn,empty]; simp [ways]
    simp [excess,c,show rank n=0 from rz]
    positivity
  · have rp := Nat.pos_of_ne_zero rz
    have lower := excess_upper hn rp
    have st := stirling_upper rp
    have logb := (Real.log_le_log (by exact_mod_cast rp : (0:ℝ)<r) rt).trans (Real.log_le_rpow_div Tp.le he)
    have pt (d : ℕ) (hd : d∈inner n) : Real.log (1+(r:ℝ)/d) ≤ ((2/s)*(T:ℝ)^s)*(d:ℝ)^(-s) := by
      have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors (inner_allow hd)
      have x := log_one ((r:ℝ)/d) s (by positivity) sp s1
      rw [Real.div_rpow (Nat.cast_nonneg _) dp.le] at x
      rw [Real.rpow_neg dp.le]
      have a := Real.rpow_le_rpow (Nat.cast_nonneg _) rt sp.le
      have b := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a (Real.rpow_nonneg dp.le s)) (by positivity : (0:ℝ) ≤ 2/s)
      simpa only [div_eq_mul_inv,mul_assoc] using x.trans b
    have total := sum_le_sum pt
    rw [← mul_sum] at total
    have rem : (∑ d ∈ inner n,(d:ℝ)^(-s)) ≤ negMoment s n :=
      sum_le_sum_of_subset_of_nonneg (fun _ hd => inner_allow hd) (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have bound := mul_le_mul_of_nonneg_left (rem.trans (M n)) (by positivity : 0 ≤ (2/s)*(T:ℝ)^s)
    have z := Real.rpow_le_rpow_of_exponent_le ht se
    rw [Real.rpow_add Tp] at z
    have top := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (2/s)*C)
    change _ ≤ (1+1/e+(2/s)*C)*(T:ℝ)^e
    change excess n ≤ (r:ℝ)+Real.log r.factorial-r*Real.log r+∑ d ∈ inner n,Real.log (1+(r:ℝ)/d) at lower
    change _ ≤ (2/s*(T:ℝ)^s)*(C*(T:ℝ)^s) at bound
    simp only [div_eq_mul_inv,one_mul] at top bound total lower logb ⊢
    nlinarith only [lower,st,total,bound,top,logb,U]

theorem survey_mono (ds : List ℕ) (N : ℕ) {f g : ℕ → ℝ} (h : ∀ a,f a ≤ g a) :
    survey ds N f ≤ survey ds N g := by
  induction ds generalizing f g with
  | nil => exact h 0
  | cons d ds ih => exact sum_le_sum fun i _ => ih fun a => h (d*i+a)

theorem survey_ext (ds : List ℕ) (N : ℕ) {f g : ℕ → ℝ} (h : ∀ a,f a=g a) :
    survey ds N f=survey ds N g := congrArg (survey ds N) (funext h)

theorem survey_scale (ds : List ℕ) (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    survey ds N (fun a => c*f a)=c*survey ds N f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => simp only [survey,ih,Finset.mul_sum]

theorem survey_add (ds : List ℕ) (N : ℕ) (f g : ℕ → ℝ) :
    survey ds N (fun a => f a+g a)=survey ds N f+survey ds N g := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih => simp only [survey,ih,sum_add_distrib]

theorem survey_zero (ds : List ℕ) (N : ℕ) : survey ds N (fun _ => 0)=0 := by
  simpa using survey_scale ds N 0 (fun _ => 1)

def slice (ws : List ℕ) (m a : ℕ) : ℝ := if a ≤ m then (ways ws (m-a):ℝ) else 0

theorem split_ways (hs ls : List ℕ) (N m : ℕ) (mn : m ≤ N) (pos : ∀ d∈hs,0<d) :
    survey hs N (slice ls m)=(ways (hs++ls) m:ℝ) := by
  induction hs generalizing m with
  | nil => simp [survey,slice]
  | cons d ds ih =>
    have dp := pos d (by simp)
    have tail : ∀ x∈ds,0<x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    simp only [survey,List.cons_append,ways,Nat.cast_sum]
    let f (i : ℕ) := survey ds N (fun a => slice ls m (d*i+a))
    have small : range (m/d+1) ⊆ range (N/d+1) := range_mono (by have h : m/d ≤ N/d := Nat.div_le_div_right mn; omega)
    have outside (i : ℕ) (_ : i∈range (N/d+1)) (out : i∉range (m/d+1)) : f i=0 := by
      have far : m<d*i := by
        by_contra! le
        have z := (Nat.le_div_iff_mul_le dp).mpr (by simpa [Nat.mul_comm] using le : i*d ≤ m)
        exact out (mem_range.mpr (by omega))
      apply (survey_ext ds N (g := fun _ => 0) (fun a => if_neg (by omega : ¬ d*i+a ≤ m))).trans
      exact survey_zero ds N
    change ∑ i ∈ range (N/d+1),f i=_
    rw [← sum_subset small outside]
    apply sum_congr rfl
    intro i hi
    have fit : d*i ≤ m := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le dp).mp (by simpa using hi)
    apply (survey_ext ds N (g := slice ls (m-d*i)) ?_).trans (ih (m-d*i) (by omega) tail)
    intro a
    simp only [slice]
    have off : d*i+a ≤ m ↔ a ≤ m-d*i := by omega
    simp only [off,Nat.sub_add_eq]

def decay (t : ℝ) (a : ℕ) := Real.exp (-t*a)

noncomputable def Z (ds : List ℕ) (N : ℕ) (t : ℝ) := survey ds N (decay t)

theorem Z_cons (d : ℕ) (ds : List ℕ) (N : ℕ) (t : ℝ) :
    Z (d::ds) N t=(∑ i ∈ range (N/d+1),decay t (d*i))*Z ds N t := by
  rw [sum_mul]
  change (∑ i ∈ range (N/d+1),survey ds N (fun a => decay t (d*i+a)))=_
  apply sum_congr rfl
  intro i _
  apply (survey_ext ds N (g := fun a => decay t (d*i)*decay t a) ?_).trans (survey_scale ..)
  intro a
  simp only [decay,Nat.cast_add,mul_add,Real.exp_add]

theorem Z_pos (ds : List ℕ) (N : ℕ) (t : ℝ) : 0<Z ds N t := by
  induction ds with
  | nil => simp [Z,survey,decay]
  | cons d ds ih =>
    rw [Z_cons]
    exact mul_pos (sum_pos (fun _ _ => Real.exp_pos _) ⟨0,by simp⟩) ih

theorem geom_double (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : ℕ) :
    ∑ i ∈ range j,q^i ≤ 2*∑ i ∈ range j,(q^2)^i := by
  have p : ∑ i ∈ range (2*j),q^i=(1+q)*∑ i ∈ range j,(q^2)^i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,pow_succ q (2*j),pow_mul q 2 j]
      ring
  have bound := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : j ≤ 2*j)) (fun i _ _ => pow_nonneg h0 i)
  rw [p] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith : 1+q ≤ 2) (sum_nonneg fun i _ => pow_nonneg (sq_nonneg q) i))

theorem Z_double (ds : List ℕ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Z ds N (t/2) ≤ 2^ds.length*Z ds N t := by
  induction ds with
  | nil => simp [Z,survey,decay]
  | cons d ds ih =>
    rw [Z_cons,Z_cons,List.length_cons,pow_succ]
    let q := Real.exp (-(t/2)*d)
    have q1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) d)])
    have a := geom_double q (Real.exp_pos _).le q1 (N/d+1)
    have Q (i : ℕ) : decay (t/2) (d*i)=q^i := by
      unfold decay q; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have R (i : ℕ) : decay t (d*i)=(q^2)^i := by
      unfold decay q; rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; push_cast; congr 1; ring
    simp only [Q,R]
    have b := mul_le_mul a ih (Z_pos ds N (t/2)).le (by positivity)
    linarith only [b]

def normSlice (ls : List ℕ) (N a : ℕ) := slice ls N a * unit ls N

theorem unit_nonneg (ls : List ℕ) (N : ℕ) : 0 ≤ unit ls N := by unfold unit; positivity

theorem point_volume (ls : List ℕ) (N a : ℕ) (hp : 0<N) (fit : a ≤ N) (pos : ∀ d∈ls,0<d) :
    (1-(a:ℝ)/N)^ls.length ≤ normSlice ls N a ∧
    normSlice ls N a ≤ (1-(a:ℝ)/N+(ls.sum:ℝ)/N)^ls.length := by
  obtain ⟨lo,up⟩ := simplex ls pos (N-a)
  have np : (0:ℝ)<N := by exact_mod_cast hp
  let W := (ways ls (N-a):ℝ)*ls.length.factorial*ls.prod
  have lr : ((N:ℝ)-a)^ls.length ≤ W := by
    dsimp only [W]; rw [← Nat.cast_sub fit]; exact_mod_cast lo
  have ur : W ≤ ((N:ℝ)-a+ls.sum)^ls.length := by
    dsimp only [W]; rw [← Nat.cast_sub fit,← Nat.cast_add]; exact_mod_cast up
  have ne : (N:ℝ)≠0 := np.ne'
  have l : 1-(a:ℝ)/N=((N:ℝ)-a)/N := by field_simp
  have u : 1-(a:ℝ)/N+(ls.sum:ℝ)/N=((N:ℝ)-a+ls.sum)/N := by field_simp
  have eq : normSlice ls N a=W/(N:ℝ)^ls.length := by
    simp only [normSlice,slice,if_pos fit,unit,W]; ring
  rw [eq,u,l,div_pow,div_pow]
  exact ⟨div_le_div_of_nonneg_right lr (pow_nonneg np.le _),div_le_div_of_nonneg_right ur (pow_nonneg np.le _)⟩

theorem point_upper (ls : List ℕ) (N a : ℕ) (hp : 0<N) (pos : ∀ d∈ls,0<d) :
    normSlice ls N a ≤ Real.exp (ls.length*(ls.sum:ℝ)/N)*decay ((ls.length:ℝ)/N) a := by
  have np : (0:ℝ)<N := by exact_mod_cast hp
  by_cases h : a ≤ N
  · have u := (point_volume ls N a hp h pos).2
    have v : 0 ≤ 1-(a:ℝ)/N+(ls.sum:ℝ)/N := by
      have q := (div_le_one np).mpr (by exact_mod_cast h : (a:ℝ) ≤ N)
      linarith only [q,show (0:ℝ) ≤ ls.sum/N by positivity]
    let y := -(a:ℝ)/N+(ls.sum:ℝ)/N
    have scale := pow_le_pow_left₀ v (by have E := Real.add_one_le_exp y; calc _ = y+1 := by dsimp [y]; ring
                                                                 _ ≤ _ := E : _ ≤ Real.exp y) ls.length
    apply u.trans (scale.trans ?_)
    rw [← Real.exp_nat_mul,decay,← Real.exp_add]
    apply le_of_eq; congr 1; dsimp [y]; ring
  · simp only [normSlice,slice,if_neg h,zero_mul,decay]
    positivity

theorem log_survival {u x : ℝ} (u0 : 0 ≤ u) (ux : u ≤ x) (xsmall : x ≤ 1/2) :
    -u-2*x^2 ≤ Real.log (1-u) := by
  have good : 0<1-u := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos good)
  have ut := mul_nonneg (sub_nonneg.mpr ux) (show 0 ≤ x+u by linarith)
  have b := mul_nonneg (show 0 ≤ 1-2*u by linarith) (sq_nonneg x)
  rw [le_sub_iff_add_le,← le_sub_iff_add_le'] 
  rw [inv_eq_one_div,div_le_iff₀ good]
  nlinarith only [ut,b]

theorem point_lower (ls : List ℕ) (N a : ℕ) (hp : 0<N) (pos : ∀ d∈ls,0<d)
    (x : ℝ) (_xp : 0≤x) (small : x ≤ 1/2) :
    Real.exp (-2*ls.length*x^2)*decay ((ls.length:ℝ)/N) a ≤ normSlice ls N a+
      (Real.exp (-2*ls.length*x^2)*Real.exp (-ls.length*x/2))*decay (((ls.length:ℝ)/N)/2) a := by
  have np : (0:ℝ)<N := by exact_mod_cast hp
  let u := (a:ℝ)/N
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  by_cases ux : u ≤ x
  · have fa : (a:ℝ) ≤ N := (div_le_one np).mp (by dsimp [u] at ux; linarith)
    have h := (point_volume ls N a hp (by exact_mod_cast fa) pos).1
    have lv := mul_le_mul_of_nonneg_left (log_survival u0 ux small) (Nat.cast_nonneg (α:=ℝ) ls.length)
    have ex := Real.exp_le_exp.mpr lv
    rw [Real.exp_nat_mul (Real.log (1-u)) ls.length,Real.exp_log (by linarith : 0<1-u)] at ex
    have eq : Real.exp (-2*ls.length*x^2)*decay ((ls.length:ℝ)/N) a=
        Real.exp ((ls.length:ℝ)*(-u-2*x^2)) := by unfold decay; rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    rw [eq]
    exact le_trans (ex.trans h) (le_add_of_nonneg_right (by unfold decay; positivity))
  · have b : -(↑ls.length / (N:ℝ))*(a:ℝ) ≤ -(ls.length:ℝ)*x/2+-((ls.length:ℝ)/N/2)*a := by
      dsimp [u] at ux
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge ux) (Nat.cast_nonneg (α:=ℝ) ls.length)
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith only [h]
    have ex := Real.exp_le_exp.mpr b
    rw [Real.exp_add] at ex
    have z := mul_le_mul_of_nonneg_left ex (Real.exp_pos (-2*ls.length*x^2)).le
    have ns : 0 ≤ normSlice ls N a := by unfold normSlice slice; split <;> exact mul_nonneg (by positivity) (unit_nonneg _ _)
    unfold decay
    linarith only [ns,z]

theorem sum_slices (hs ls : List ℕ) (n : ℕ) (pos : ∀ d∈hs,0<d) :
    survey hs n (normSlice ls n) = (ways (hs++ls) n:ℝ)*unit ls n := by
  have e := survey_ext hs n (f := normSlice ls n) (g := fun a => unit ls n*slice ls n a)
    (fun a => mul_comm _ _)
  rw [e,survey_scale,split_ways hs ls n n le_rfl pos,mul_comm]

theorem sandwich (hs ls : List ℕ) (N : ℕ) (hp : 0<N) (pos : ∀ d∈hs,0<d) (pos' : ∀ d∈ls,0<d)
    (x : ℝ) (xp : 0 ≤ x) (small : x ≤ 1/2) :
    let l := (ls.length:ℝ)
    let density := (ways (hs++ls) N:ℝ)*unit ls N/Z hs N (l/N)
    Real.exp (-2*l*x^2)*(1-2^hs.length*Real.exp (-l*x/2)) ≤ density ∧
       density ≤ Real.exp (l*(ls.sum:ℝ)/N) := by
  dsimp only
  let l := (ls.length:ℝ)
  let t := l/N
  let A := Real.exp (-2*l*x^2)
  let B := Real.exp (-l*x/2)
  let E := Real.exp (l*(ls.sum:ℝ)/N)
  have tt : 0 ≤ t := by dsimp [t,l]; positivity
  have h := survey_mono hs N (point_upper ls N · hp pos')
  rw [sum_slices hs ls N pos,survey_scale] at h
  change _ ≤ E*Z hs N t at h
  have lo := survey_mono hs N (fun a => point_lower ls N a hp pos' x xp small)
  rw [survey_scale,survey_add,sum_slices hs ls N pos,survey_scale] at lo
  change A*Z hs N t ≤ _+(A*B)*Z hs N (t/2) at lo
  have bd := mul_le_mul_of_nonneg_left (Z_double hs N tt)
    (by dsimp [A,B]; positivity : 0 ≤ A*B)
  change A*(1-2^hs.length*B) ≤ _/Z hs N t ∧ _/Z hs N t ≤ E
  constructor
  · apply (le_div_iff₀ (Z_pos ..)).mpr
    nlinarith only [bd,lo]
  · exact (div_le_iff₀ (Z_pos ..)).mpr h

def largePart (n d : ℕ) : Prop := n < tau n^3*d

instance (n d : ℕ) : Decidable (largePart n d) := Nat.decLt _ _

def large (n : ℕ) := (inner n).filter (largePart n)

def light (n : ℕ) := (inner n).filter (fun d => ¬largePart n d)

theorem cover (n : ℕ) : large n ∪ light n=inner n := filter_union_filter_not_eq ..

theorem separate (n : ℕ) : Disjoint (large n) (light n) := disjoint_filter_filter_not ..

theorem dimensions {n : ℕ} (hn : 1<n) : (large n).card+(light n).card+2=tau n := by
  rw [← card_union_of_disjoint (separate n),cover]
  exact rank_card hn

theorem light_mesh {n : ℕ} (hn : 1<n) :
    (light n).card*(∑ d ∈ light n,(d:ℝ))/(n:ℝ) ≤ 1/(tau n:ℝ) := by
  have ct := dimensions hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have tp : (0:ℝ)<tau n := by exact_mod_cast (show 0<tau n by omega)
  have point (d : ℕ) (hd : d∈light n) : (tau n:ℝ)^3*d ≤ n := by
    exact_mod_cast le_of_not_gt (mem_filter.mp hd).2
  have tot := sum_le_sum point
  rw [← mul_sum,sum_const,nsmul_eq_mul] at tot
  have L : ((light n).card:ℝ) ≤ tau n := by exact_mod_cast (show (light n).card ≤ tau n by omega)
  have L2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (light n).card) L 2
  have T1 : (1:ℝ) ≤ tau n := by exact_mod_cast (show 1 ≤ tau n by omega)
  have mid := mul_le_mul_of_nonneg_left tot (Nat.cast_nonneg (α:=ℝ) (light n).card)
  have cap := mul_le_mul_of_nonneg_right L2 np.le
  have s0 : 0 ≤ ∑ d ∈ light n,(d:ℝ) := sum_nonneg fun d _ => Nat.cast_nonneg _
  apply (div_le_div_iff₀ np tp).mpr
  apply (le_of_mul_le_mul_left _ (pow_pos tp 2))
  nlinarith only [mid,cap]

theorem few_large :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1<n → ((large n).card:ℝ) ≤ C*(tau n:ℝ)^(1/8:ℝ) := by
  let s : ℝ := 1/32
  have sp : 0<s := by norm_num [s]
  obtain ⟨C,Cp,M⟩ := moment_small s s sp sp
  refine ⟨C,Cp,fun n hn => ?_⟩
  let T := tau n
  have ct := dimensions hn
  have tp : (0:ℝ)<T := by dsimp only [T]; exact_mod_cast (show 0<tau n by omega)
  have sub : large n ⊆ inner n := filter_subset _ _
  have point (d : ℕ) (hd : d∈large n) : (1:ℝ) ≤ (T:ℝ)^(3*s)*(n/d:ℕ)^(-s) := by
    have dv := inner_allow (sub hd)
    have dp := Nat.pos_of_mem_divisors dv
    have mult := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors dv)
    have qp : (0:ℝ)<(n/d:ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors dv)) dp
    have bound : n/d ≤ T^3 := by
      have z : n<T^3*d := (mem_filter.mp hd).2
      exact le_of_lt ((Nat.div_lt_iff_lt_mul dp).mpr z)
    have pw := Real.rpow_le_rpow (le_of_lt qp) (by exact_mod_cast bound : (↑(n/d):ℝ) ≤ (T:ℝ)^3) sp.le
    rw [← Real.rpow_natCast_mul tp.le] at pw
    rw [Real.rpow_neg qp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos qp _),one_mul]
    exact pw
  have h := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  have cut := sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (n/d)) (-s))
  rw [dual_sum hn (fun d => (d:ℝ)^(-s))] at cut
  have rem : (∑ d ∈ inner n,(d:ℝ)^(-s)) ≤ negMoment s n :=
    sum_le_sum_of_subset_of_nonneg (fun _ hd => inner_allow hd) (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have w := mul_le_mul_of_nonneg_left (cut.trans (rem.trans (M n))) (Real.rpow_nonneg tp.le (3*s))
  have eq : (T:ℝ)^(1/8:ℝ)=(T:ℝ)^(3*s)*(T:ℝ)^s := by
    rw [← Real.rpow_add tp]; congr 1; norm_num [s]
  change (↑(large n).card:ℝ) ≤ C*(T:ℝ)^(1/8:ℝ)
  rw [eq]
  change _ ≤ (T:ℝ)^(3*s)*(C*(T:ℝ)^s) at w
  calc
    _ ≤ _ := h.trans w
    _ = _ := by ring

def cutoffRatio (n : ℕ) :=
  core n*unit (light n).toList n/Z (large n).toList n ((light n).card/n : ℝ)

theorem split_core {n : ℕ} (hn : 1<n) : core n=ways ((large n).toList++(light n).toList) n := by
  have dis := separate n
  have nd : ((large n).toList++(light n).toList).Nodup := by
    rw [List.nodup_append']; exact ⟨nodup_toList _,nodup_toList _,fun x hx hy => disjoint_left.mp dis (mem_toList.mp hx) (mem_toList.mp hy)⟩
  have eq : ((large n).toList++(light n).toList).toFinset=inner n := by simp [cover]
  have pos (d : ℕ) (h : d∈(large n).toList++(light n).toList) : 0<d :=
    Nat.pos_of_mem_divisors (inner_allow (eq ▸ List.mem_toFinset.mpr h))
  rw [ways_eq _ nd pos,eq,core,count_eq n hn,Nat.add_sub_cancel]

theorem cutoff_bounds {n : ℕ} (hn : 1<n) (x : ℝ) (xp : 0≤x) (xs : x ≤ 1/2) :
    Real.exp (-2*(light n).card*x^2)*(1-2^(large n).card*Real.exp (-((light n).card:ℝ)*x/2)) ≤ cutoffRatio n ∧
    cutoffRatio n ≤ Real.exp (1/(tau n:ℝ)) := by
  have pos {s : Finset ℕ} (sub : s ⊆ inner n) (d : ℕ) (hd : d∈s.toList) :=
    Nat.pos_of_mem_divisors (inner_allow (sub (mem_toList.mp hd)))
  have b := sandwich (large n).toList (light n).toList n (by omega) (pos (filter_subset _ _)) (pos (filter_subset _ _)) x xp xs
  simp only [length_toList,sum_toList,← split_core hn] at b
  change _ ≤ cutoffRatio n ∧ cutoffRatio n ≤ _ at b
  exact ⟨b.1,b.2.trans (Real.exp_le_exp.mpr (by push_cast; exact light_mesh hn))⟩

theorem tau_limit : Tendsto (fun n => (tau n:ℝ)) manyDivisors atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap

theorem pow_up {u : ℝ} (hu : 0<u) :
    Tendsto (fun n => (tau n:ℝ)^u) manyDivisors atTop := (tendsto_rpow_atTop hu).comp tau_limit

theorem pow_down {u : ℝ} (hu : u<0) :
    Tendsto (fun n => (tau n:ℝ)^u) manyDivisors (𝓝 0) := by
  simpa only [neg_neg,Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hu)).comp tau_limit

theorem eventually_sizes :
    ∀ᶠ n in manyDivisors, 1<n ∧ (1:ℝ) ≤ tau n ∧
      (tau n:ℝ)/2 ≤ (light n).card ∧ ((light n).card:ℝ) ≤ tau n := by
  obtain ⟨C,Cp,hc⟩ := few_large
  filter_upwards [tau_limit.eventually_ge_atTop 8,(pow_up (by norm_num : (0:ℝ)<7/8)).eventually_ge_atTop (4*C)] with n big largePow
  have tp : 0<(tau n:ℝ) := by linarith
  have hn : 1<n := by
    have h := Nat.card_divisors_le_self n
    change tau n ≤ n at h
    have hn0 : 8 ≤ tau n := by exact_mod_cast big
    omega
  have dims := dimensions hn
  have dr : ((large n).card:ℝ)+(light n).card+2=tau n := by exact_mod_cast dims
  have z := mul_le_mul_of_nonneg_right largePow (Real.rpow_nonneg tp.le (1/8))
  have pw : (tau n:ℝ)^(7/8:ℝ)*(tau n:ℝ)^(1/8:ℝ)=tau n := by rw [← Real.rpow_add tp]; norm_num
  rw [pw] at z
  exact ⟨hn,by linarith,by linarith only [dr,z,hc n hn,big],by linarith only [dr,Nat.cast_nonneg (α:=ℝ) (large n).card]⟩

theorem cutoff_limit : Tendsto cutoffRatio manyDivisors (𝓝 1) := by
  let T (n : ℕ) := (tau n:ℝ)
  let x (n : ℕ) := (T n)^(-(2/3):ℝ)
  obtain ⟨C,Cp,smallH⟩ := few_large
  have width : Tendsto x manyDivisors (𝓝 0) := pow_down (by norm_num)
  have loss : Tendsto (fun n => Real.exp (-2*T n^(-(1/3):ℝ))) manyDivisors (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (-2:ℝ))).mul (pow_down (by norm_num : -(1/3:ℝ)<0))
    simpa [T] using z.rexp
  have tail : Tendsto (fun n => Real.exp (-(T n^(1/3:ℝ))/8)) manyDivisors (𝓝 0) := by
    have z := (pow_up (by norm_num : (0:ℝ)<1/3)).atTop_mul_const (by norm_num : (0:ℝ)<1/8)
    simpa only [neg_div,neg_mul,div_eq_mul_inv,one_mul,T,Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp z
  have lower := loss.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub tail)
  have upper : Tendsto (fun n => Real.exp (1/T n)) manyDivisors (𝓝 1) := by
    simpa [one_div,T] using (tendsto_inv_atTop_zero.comp tau_limit).rexp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero,mul_one] using lower) upper ?_ ?_
  · filter_upwards [eventually_sizes,width.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      (pow_up (by norm_num : (0:ℝ)<5/24)).eventually_ge_atTop (8*C*Real.log 2)] with n sizes xs K
    obtain ⟨hn,one,half,full⟩ := sizes
    have tp : 0<T n := zero_lt_one.trans_le one
    have xp : 0<x n := Real.rpow_pos_of_pos tp _
    have b := (cutoff_bounds hn (x n) xp.le xs).1
    have sq : T n*(x n)^2=T n^(-(1/3):ℝ) := by
      dsimp only [x]; rw [← Real.rpow_natCast,← Real.rpow_mul tp.le]
      conv_lhs => lhs; rw [← Real.rpow_one (T n)]
      rw [← Real.rpow_add tp]; congr 1; norm_num
    have lin : T n*x n=T n^(1/3:ℝ) := by
      dsimp [x]; conv_lhs => lhs; rw [← Real.rpow_one (T n)]
      rw [← Real.rpow_add tp]; norm_num
    have p := mul_le_mul_of_nonneg_right full (sq_nonneg (x n))
    have E := Real.exp_le_exp.mpr (by linarith only [p,sq] : -2*T n^(-(1/3):ℝ) ≤ -2*(light n).card*(x n)^2)
    have P := mul_le_mul_of_nonneg_right K (Real.rpow_nonneg tp.le (1/8))
    change _ ≤ T n^(5/24:ℝ)*T n^(1/8:ℝ) at P
    rw [← Real.rpow_add tp,show (5/24:ℝ)+1/8=1/3 by norm_num] at P
    have h := mul_le_mul_of_nonneg_right (smallH n hn) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have l := mul_le_mul_of_nonneg_right half xp.le
    change T n/2*x n ≤ ((light n).card:ℝ)*x n at l
    change _ ≤ C*T n^(1/8:ℝ)*Real.log 2 at h
    have ev : 2^(large n).card*Real.exp (-((light n).card:ℝ)*x n/2) ≤ Real.exp (-(T n^(1/3:ℝ))/8) := by
      have pow2 : (2:ℝ)^(large n).card=Real.exp ((large n).card*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      rw [pow2,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [P,h,l,lin]
    have non : 0 ≤ 1-Real.exp (-(T n^(1/3:ℝ))/8) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by have v := Real.rpow_nonneg tp.le (1/3); linarith))
    exact (mul_le_mul E (sub_le_sub_left ev 1) non (Real.exp_pos _).le).trans b
  · filter_upwards [eventually_sizes] with n h
    exact (cutoff_bounds h.1 0 le_rfl (by norm_num)).2

theorem denom_pos {a : ℝ} (ha : 0<a) : 0<1-Real.exp (-a) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem factor_pos {a : ℝ} (ha : 0<a) : 0<factor a := one_div_pos.mpr (denom_pos ha)

theorem corrected_factor {a : ℝ} (ha : 0<a) : 1 ≤ a*factor a ∧ a*factor a ≤ Real.exp a := by
  have D := denom_pos ha
  have low := Real.add_one_le_exp (-a)
  have up := Real.add_one_le_exp a
  have eb : Real.exp a*Real.exp (-a)=1 := by rw [← Real.exp_add]; simp
  unfold factor
  rw [mul_one_div,le_div_iff₀ D,div_le_iff₀ D]
  constructor <;> nlinarith only [low,up,eb]

theorem factor_shrink {a b : ℝ} (ha : 0<a) (ab : a ≤ b) :
    factor b ≤ factor a ∧ factor a ≤ (b/a)*factor b := by
  have hb := ha.trans_le ab
  have da := denom_pos ha
  have db := denom_pos hb
  constructor
  · exact one_div_le_one_div_of_le da (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith : -b ≤ -a)) _)
  · let c := a/b
    have c0 : 0 ≤ c := (div_pos ha hb).le
    have c1 : c ≤ 1 := (div_le_one hb).mpr ab
    have cv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-b)) (sub_nonneg.mpr c1) c0 (by ring : 1-c+c=1)
    have eq : c*(-b) = -a := by dsimp only [c]; field_simp
    simp only [smul_eq_mul,mul_zero,zero_add,eq,Real.exp_zero,mul_one] at cv
    have z := mul_le_mul_of_nonneg_right cv hb.le
    have cb : c*b=a := div_mul_cancel₀ _ hb.ne'
    have cbe := congrArg (fun y : ℝ => y*Real.exp (-b)) cb
    change c*b*Real.exp (-b)=a*Real.exp (-b) at cbe
    unfold factor
    rw [mul_one_div,div_le_iff₀ da,div_mul_eq_mul_div,le_div_iff₀ db,one_mul,div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith only [z,cb,cbe]

theorem finite_factor (d N : ℕ) (dp : 0<d) (t : ℝ) (tp : 0<t) :
    (1-Real.exp (-t*N))*factor (t*d) ≤ ∑ i ∈ range (N/d+1),decay t (d*i) ∧
    (∑ i ∈ range (N/d+1),decay t (d*i)) ≤ factor (t*d) := by
  let a := t*d
  let q := Real.exp (-a)
  have ap : 0<a := by dsimp [a]; positivity
  have D := denom_pos ap
  have exact_sum (k : ℕ) : (∑ i ∈ range k,q^i)*(1-q)=1-q^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  have tied (i : ℕ) : decay t (d*i)=q^i := by
    unfold decay q a; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  simp only [tied]
  have nn : N ≤ (N/d+1)*d := by have h := Nat.mod_lt N dp; have z := Nat.mod_add_div N d; rw [Nat.add_mul,one_mul,Nat.mul_comm (N/d) d]; omega
  have endp : q^(N/d+1) ≤ Real.exp (-t*N) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have r : (N:ℝ) ≤ (↑(N/d+1):ℝ)*d := by exact_mod_cast nn
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_left r tp.le]
  have ident := exact_sum (N/d+1)
  have dg : 0<1-q := D
  change _*(1/(1-q)) ≤ _ ∧ _ ≤ 1/(1-q)
  rw [mul_one_div,div_le_iff₀ dg,le_div_iff₀ dg]
  constructor
  · linarith only [ident,endp]
  · linarith only [ident,pow_nonneg (Real.exp_pos (-a)).le (N/d+1)]

theorem model_pos {ws : List ℕ} (pos : ∀ d∈ws,0<d) {t : ℝ} (tp : 0<t) : 0 < modelProduct ws t := by
  induction ws with
  | nil => simp [modelProduct]
  | cons d ds ih =>
    have := pos d (by simp)
    exact mul_pos (factor_pos (by positivity : 0<t*d)) (ih (fun x hx => pos x (List.mem_cons_of_mem _ hx)))

theorem large_model (ws : List ℕ) (N : ℕ) {s t : ℝ} (sp : 0<s) (st : s ≤ t) (pos : ∀ d∈ws,0<d) :
    (1-Real.exp (-s*N))^ws.length*modelProduct ws t ≤ Z ws N s ∧
    Z ws N s ≤ (t/s)^ws.length*modelProduct ws t := by
  have tp := sp.trans_le st
  have Y : 0 ≤ 1-Real.exp (-s*N) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg sp.le (Nat.cast_nonneg (α:=ℝ) N)]))
  induction ws with
  | nil => simp [Z,survey,decay,modelProduct]
  | cons d ds ih =>
    have dp := pos d (by simp)
    have dr : (0:ℝ)<d := by exact_mod_cast dp
    have sub (x : ℕ) (hx : x∈ds) := pos x (List.mem_cons_of_mem _ hx)
    obtain ⟨lb,ub⟩ := ih sub
    have f := finite_factor d N dp s sp
    have g := factor_shrink (mul_pos sp dr) (mul_le_mul_of_nonneg_right st dr.le)
    have eq : (t*d)/(s*d)=t/s := by field_simp
    rw [eq] at g
    have one := (mul_le_mul_of_nonneg_left g.1 Y).trans f.1
    have two := f.2.trans g.2
    have low := mul_le_mul one lb (mul_nonneg (pow_nonneg Y _) (model_pos sub tp).le) (sum_nonneg fun i _ => (Real.exp_pos _).le)
    have high := mul_le_mul two ub (Z_pos ds N _).le (mul_nonneg (div_pos tp sp).le (factor_pos (mul_pos tp dr)).le)
    rw [Z_cons,List.length_cons,pow_succ,pow_succ]
    change _*(factor (t*d)*modelProduct ds t) ≤ _ ∧ _ ≤ _*(factor (t*d)*modelProduct ds t)
    constructor <;> linarith only [low,high]

theorem mesh_factor (ws : List ℕ) {t : ℝ} (tp : 0<t) (pos : ∀ d∈ws,0<d) :
   1 ≤ modelProduct ws t*t^ws.length*ws.prod ∧
   modelProduct ws t*t^ws.length*ws.prod ≤ Real.exp (t*ws.sum) := by
  induction ws with
  | nil => simp [modelProduct]
  | cons d ds ih =>
    have dp := pos d (by simp)
    have a := corrected_factor (mul_pos tp (by exact_mod_cast dp : (0:ℝ)<d))
    have b := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have lo := mul_le_mul a.1 b.1 (by norm_num : (0:ℝ) ≤ 1) (by linarith only [a.1] : 0 ≤ t*d*factor (t*d))
    have up := mul_le_mul a.2 b.2 (by linarith only [b.1]) (Real.exp_pos _).le
    simp only [List.length_cons,pow_succ,List.prod_cons,Nat.cast_mul,List.sum_cons,Nat.cast_add,mul_add,Real.exp_add]
    change _ ≤ factor (t*d)*modelProduct ds t*(t^ds.length*t)*((d:ℝ)*ds.prod) ∧ _
    have ee : modelProduct (d::ds) t=factor (t*d)*modelProduct ds t := rfl
    rw [ee]
    constructor <;> linarith only [lo,up]

theorem factorial_max (k j r : ℕ) (le : k+j ≤ r) :
    (k+j).factorial ≤ k.factorial*r^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
    have z := Nat.mul_le_mul le (ih (by omega))
    change (k+j+1)*(k+j).factorial ≤ _ at z
    nlinarith only [z]

def factAdjust (k h : ℕ) : ℝ := (↑(k+h):ℝ)^h*k.factorial/(k+h).factorial

theorem adjust_bounds (k h : ℕ) (kp : 0<k) :
    1 ≤ factAdjust k h ∧ factAdjust k h ≤ ((↑(k+h):ℝ)/k)^h := by
  have fp : (0:ℝ)<(k+h).factorial := by positivity
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have low := factorial_max k h (k+h) le_rfl
  have up := Nat.factorial_mul_pow_sub_le_factorial (show k≤k+h by omega)
  rw [Nat.add_sub_cancel_left] at up
  unfold factAdjust
  rw [le_div_iff₀ fp,one_mul,div_pow,div_le_div_iff₀ fp (pow_pos kr _)]
  constructor
  · rw [mul_comm]; exact_mod_cast low
  · have u : (k.factorial:ℝ)*(k:ℝ)^h ≤ (k+h:ℕ).factorial := by exact_mod_cast up
    have a := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (↑(k+h):ℝ)^h)
    linarith only [a]

theorem ratio_power (k h : ℕ) (kp : 0<k) :
    ((↑(k+h):ℝ)/k)^h ≤ Real.exp ((h:ℝ)^2/k) := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have eq : (↑(k+h):ℝ)/k=1+(h:ℝ)/k := by push_cast; field_simp
  have z := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (↑(k+h):ℝ)/k)
      (by rw [eq,add_comm]; exact Real.add_one_le_exp _ : _ ≤ Real.exp ((h:ℝ)/k)) h
  rw [← Real.exp_nat_mul] at z
  have eq2 : (h:ℝ)*((h:ℝ)/k)=(h:ℝ)^2/k := by ring
  rwa [eq2] at z

def Hproduct (n : ℕ) := modelProduct (large n).toList ((rank n:ℝ)/n)

def tiltRatio (n : ℕ) := Z (large n).toList n ((light n).card/n:ℝ)/Hproduct n

def volumeRatio (n : ℕ) := mainTerm n*unit (light n).toList n/Hproduct n

theorem model_cover (n : ℕ) (t : ℝ) : modelProduct (inner n).toList t=
    modelProduct (large n).toList t*modelProduct (light n).toList t := by
  simp only [modelProduct,prod_map_toList]
  rw [← prod_union (separate n),cover]

theorem term_positive {n : ℕ} (hn : 1<n) (rk : 0<rank n) : 0 < mainTerm n := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0:ℝ)<rank n := by exact_mod_cast rk
  have p := model_pos (ws := (inner n).toList) (fun d h => Nat.pos_of_mem_divisors (inner_allow (mem_toList.mp h))) (div_pos rp np)
  unfold mainTerm; positivity

theorem parts_ratio_bounds {n : ℕ} (hn : 1<n) (kp : 0<(light n).card) :
    let k := ((light n).card:ℝ)
    let h := ((large n).card:ℝ)
    let r := (rank n:ℝ)
    1-h*Real.exp (-k) ≤ tiltRatio n ∧ tiltRatio n ≤ Real.exp (h^2/k) ∧
      1 ≤ volumeRatio n ∧ volumeRatio n ≤ Real.exp (h^2/k+r*((light n).toList.sum:ℝ)/n) := by
  dsimp only
  let k := (light n).card
  let h := (large n).card
  let r := rank n
  let L := (light n).toList
  let H := (large n).toList
  have dims := dimensions hn
  have card := rank_card hn
  have eq : k+h=r := by dsimp only [k,h,r]; dsimp [tau] at dims; omega
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have rk : 0<r := by omega
  have rp : (0:ℝ)<r := by exact_mod_cast rk
  let s := (k:ℝ)/n
  let t := (r:ℝ)/n
  have sp : 0<s := div_pos kr np
  have tp : 0<t := div_pos rp np
  have st : s ≤ t := div_le_div_of_nonneg_right (by exact_mod_cast (show k ≤ r by omega)) np.le
  have pos {v : Finset ℕ} (sub : v ⊆ inner n) (d : ℕ) (hd : d∈v.toList) := Nat.pos_of_mem_divisors (inner_allow (sub (mem_toList.mp hd)))
  have posH := pos (filter_subset (largePart n) (inner n))
  have posL := pos (filter_subset (fun d => ¬largePart n d) (inner n))
  have P := model_pos posH tp
  have hp' : 0<Hproduct n := P
  have zz := large_model H n sp st posH
  have sn : -s*n=-(k:ℝ) := by dsimp [s]; field_simp
  have ts : t/s=(r:ℝ)/k := by dsimp [s,t]; field_simp
  have lenH : H.length=h := length_toList _
  have lenL : L.length=k := length_toList _
  rw [sn,ts,lenH] at zz
  have adj := adjust_bounds k h kp
  have rate := ratio_power k h kp
  rw [eq] at rate adj
  have ble := one_add_mul_le_pow (by have z := Real.exp_le_one_iff.mpr (by linarith : -(k:ℝ) ≤ 0); linarith : -2 ≤ -Real.exp (-(k:ℝ))) h
  have b : 1-(h:ℝ)*Real.exp (-(k:ℝ)) ≤ (1-Real.exp (-(k:ℝ)))^h := by simpa only [mul_neg,sub_eq_add_neg] using ble
  have tl : (1-Real.exp (-(k:ℝ)))^h ≤ tiltRatio n := (le_div_iff₀ hp').mpr zz.1
  have tu : tiltRatio n ≤ ((r:ℝ)/k)^h := (div_le_iff₀ hp').mpr zz.2
  let G := modelProduct L t*t^k*(↑(L.prod):ℝ)
  have g := mesh_factor L tp posL
  rw [lenL] at g
  have V : volumeRatio n=factAdjust k h*G := by
    unfold volumeRatio mainTerm
    rw [model_cover]
    change (((r:ℝ)^r/r.factorial*(Hproduct n*modelProduct L t))*unit L n)/Hproduct n=_
    rw [div_eq_iff hp'.ne']
    unfold unit factAdjust G
    rw [lenL,eq,← eq,pow_add]
    dsimp only [t]
    rw [← eq,div_pow]
    field_simp
  refine ⟨b.trans tl,tu.trans rate,?_,?_⟩
  · rw [V]; exact (by simpa only [G,one_mul] using mul_le_mul adj.1 g.1 (by norm_num : (0:ℝ) ≤ 1) (by linarith only [adj.1] : 0 ≤ factAdjust k h))
  · rw [V]
    have z := mul_le_mul (adj.2.trans rate) g.2 (by linarith only [g.1]) (Real.exp_pos _).le
    rw [← Real.exp_add] at z
    change _ ≤ Real.exp ((h:ℝ)^2/k+(r:ℝ)*L.sum/n)
    apply z.trans
    apply Real.exp_le_exp.mpr
    dsimp only [t]; apply le_of_eq; ring

theorem normal_limits : Tendsto tiltRatio manyDivisors (𝓝 1) ∧ Tendsto volumeRatio manyDivisors (𝓝 1) := by
  let T (n : ℕ) := (tau n:ℝ)
  obtain ⟨C,Cp,few⟩ := few_large
  let e (n : ℕ) := 2*C^2*T n^(-(3/4):ℝ)
  have elim : Tendsto e manyDivisors (𝓝 0) := by
    simpa [e,T] using (tendsto_const_nhds (x := 2*C^2)).mul (pow_down (by norm_num : -(3/4:ℝ)<0))
  have flim : Tendsto (fun n => 2/T n) manyDivisors (𝓝 0) := by
    simpa [div_eq_mul_inv,T] using (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_inv_atTop_zero.comp tau_limit)
  have low : Tendsto (fun n => 1-T n*Real.exp (-(1/2)*T n)) manyDivisors (𝓝 1) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (1/2) (by norm_num)).comp tau_limit
    simpa only [T,Function.comp_def,Real.rpow_one,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  have high : Tendsto (fun n => Real.exp (e n+2/T n)) manyDivisors (𝓝 1) := by
    simpa only [add_zero,Real.exp_zero] using (elim.add flim).rexp
  have bounds : ∀ᶠ n in manyDivisors, (1-T n*Real.exp (-(1/2)*T n) ≤ tiltRatio n ∧ tiltRatio n ≤ Real.exp (e n+2/T n)) ∧
      (1 ≤ volumeRatio n ∧ volumeRatio n ≤ Real.exp (e n+2/T n)) := by
    filter_upwards [eventually_sizes] with n good
    obtain ⟨hn,one,half,full⟩ := good
    let h := (large n).card
    let k := (light n).card
    have tp : 0<T n := zero_lt_one.trans_le one
    have kr : (0:ℝ)<k := by change T n/2 ≤ (k:ℝ) at half; linarith only [half,tp]
    have kp : 0<k := by exact_mod_cast kr
    obtain ⟨lb,ub,vlo,vup⟩ := parts_ratio_bounds hn kp
    have ct := dimensions hn
    have H : (h:ℝ) ≤ T n := by dsimp only [T]; exact_mod_cast (show h ≤ tau n by dsimp [h]; omega)
    have R : (rank n:ℝ) ≤ T n := by dsimp only [T]; exact_mod_cast (show rank n ≤ tau n by have := rank_card hn; dsimp [tau]; omega)
    have q := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) (few n hn) 2
    have mulpow : T n^(-(3/4):ℝ)*T n=(T n^(1/8:ℝ))^2 := by
      conv_lhs => rhs; rw [← Real.rpow_one (T n)]
      rw [← Real.rpow_add tp,← Real.rpow_natCast,← Real.rpow_mul tp.le]; congr 1; norm_num
    have scale : (h:ℝ)^2/k ≤ e n := by
      apply (div_le_iff₀ kr).mpr
      have g := mul_le_mul_of_nonneg_left half (show 0 ≤ e n by dsimp [e]; positivity)
      change e n*(T n/2) ≤ e n*k at g
      have E : e n*(T n/2)=C^2*(T n^(1/8:ℝ))^2 := by dsimp [e]; rw [← mulpow]; ring
      rw [E] at g
      exact (by simpa only [T,mul_pow] using q : (h:ℝ)^2 ≤ C^2*(T n^(1/8:ℝ))^2) |>.trans g
    have d : (rank n:ℝ)*((light n).toList.sum:ℝ)/n ≤ 2/T n := by
      have r2 : (rank n:ℝ) ≤ 2*k := by change T n/2 ≤ (k:ℝ) at half; linarith only [R,half]
      rw [sum_toList,Nat.cast_sum]
      have a := mul_le_mul_of_nonneg_right r2 (sum_nonneg (fun d _ => Nat.cast_nonneg (α:=ℝ) d) (s := light n))
      have v := div_le_div_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n)
      have u := light_mesh hn
      change (k:ℝ)*_/n ≤ 1/T n at u
      simp only [div_eq_mul_inv] at v u ⊢
      nlinarith only [v,u]
    have hr := mul_le_mul H (Real.exp_le_exp.mpr (by change T n/2 ≤ (k:ℝ) at half; linarith only [half] : -(k:ℝ) ≤ -(1/2)*T n))
      (Real.exp_pos _).le tp.le
    have inv : 0 ≤ 2/T n := by positivity
    exact ⟨⟨(sub_le_sub_left hr 1).trans lb,ub.trans (Real.exp_le_exp.mpr (by linarith only [scale,inv]))⟩,
      vlo,vup.trans (Real.exp_le_exp.mpr (add_le_add scale d))⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' low high (bounds.mono fun _ h => h.1.1) (bounds.mono fun _ h => h.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high (bounds.mono fun _ h => h.2.1) (bounds.mono fun _ h => h.2.2)⟩

theorem core_limit : Tendsto (fun n => (core n:ℝ)/mainTerm n) manyDivisors (𝓝 1) := by
  obtain ⟨ht,hv⟩ := normal_limits
  have b := (cutoff_limit.mul ht).div hv (by norm_num : (1:ℝ)≠0)
  simp only [mul_one,div_one] at b
  apply b.congr'
  filter_upwards [eventually_sizes] with n good
  obtain ⟨hn,one,half,_⟩ := good
  have ct := dimensions hn
  have rt := rank_card hn
  have kp : 0 < (light n).card := by exact_mod_cast (show (0:ℝ)<(light n).card by linarith only [half,one])
  have rk : 0 < rank n := by dsimp [tau] at ct; omega
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0:ℝ)<rank n := by exact_mod_cast rk
  have pp : 0 < Hproduct n := model_pos (ws := (large n).toList) (fun d h => Nat.pos_of_mem_divisors (inner_allow (mem_filter.mp (mem_toList.mp h)).1)) (div_pos rp np)
  have up : 0<unit (light n).toList n := by
    have v : 0<(light n).toList.prod := List.prod_pos (fun d h => Nat.pos_of_mem_divisors (inner_allow (mem_filter.mp (mem_toList.mp h)).1))
    unfold unit; positivity
  have mp := term_positive hn rk
  have zp := Z_pos (large n).toList n ((light n).card/n:ℝ)
  change cutoffRatio n*tiltRatio n/volumeRatio n=(core n:ℝ)/mainTerm n
  unfold cutoffRatio tiltRatio volumeRatio
  field_simp

theorem core_rank {n : ℕ} (hn : 1<n) : rank n ≤ core n := by
  rw [core,count_eq n hn,Nat.add_sub_cancel]
  apply card_le_card_of_injOn (fun (d : ℕ) => ({d}:Multiset ℕ))
  · intro d h
    have p := inner_allow h
    exact mem_bags.mpr ⟨by simpa using Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors p),
      by simpa using Nat.pos_of_mem_divisors p,by simpa using h⟩
  · intro a _ b _ eq; simpa using eq

theorem partition_asymptotic : Tendsto (fun n => (number n:ℝ)/mainTerm n) manyDivisors (𝓝 1) := by
  have grow : Tendsto (fun n => (core n:ℝ)) manyDivisors atTop := by
    apply tendsto_atTop_mono' manyDivisors _ (tau_limit.atTop_mul_const (by norm_num : (0:ℝ)<1/2))
    filter_upwards [eventually_sizes,tau_limit.eventually_ge_atTop 4] with n h big
    have c : (rank n:ℝ) ≤ core n := by exact_mod_cast core_rank h.1
    have d : (rank n:ℝ)+2=tau n := by exact_mod_cast rank_card h.1
    change (tau n:ℝ)*(1/2) ≤ core n
    linarith only [c,d,big]
  have scale := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp grow)
  have z := scale.mul core_limit
  simp only [add_zero,mul_one] at z
  apply z.congr'
  filter_upwards [eventually_sizes] with n g
  have hp := core_pos g.1
  have eq : number n=core n+1 := by rw [core,count_eq n g.1]; omega
  have cp : (core n:ℝ)≠0 := by exact_mod_cast hp.ne'
  change (1+(core n:ℝ)⁻¹)*((core n:ℝ)/mainTerm n)=(number n:ℝ)/mainTerm n
  rw [eq,Nat.cast_add,Nat.cast_one,mul_div_assoc']
  congr 1
  field_simp

theorem half_sum (f : ℕ → ℝ) (fn : ∀ i,0 ≤ f i) (anti : Antitone f) (k : ℕ) :
    ∑ i ∈ range k,f i ≤ 2*∑ i ∈ range k,f (2*i) := by
  have all (j : ℕ) : ∑ i ∈ range (2*j),f i ≤ 2*∑ i ∈ range j,f (2*i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
      linarith only [ih,anti (show 2*j ≤ 2*j+1 by omega)]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ 2*k)) (fun i _ _ => fn i)).trans (all k)

theorem survey_nonneg (ds : List ℕ) (N : ℕ) {f : ℕ → ℝ} (hf : ∀ a,0 ≤ f a) : 0 ≤ survey ds N f := by
  rw [← survey_zero ds N]
  exact survey_mono ds N hf

theorem halve (ds : List ℕ) (N : ℕ) (f : ℕ → ℝ) (pos : ∀ a,0 ≤ f a) (decr : Antitone f) :
    survey ds N f ≤ 2^ds.length*survey ds N (fun a => f (2*a)) := by
  induction ds generalizing f with
  | nil => simp [survey]
  | cons d ds ih =>
    let g (i : ℕ) := survey ds N (fun a => f (d*i+2*a))
    have gn (i : ℕ) : 0 ≤ g i := survey_nonneg ds N (fun _ => pos _)
    have ga : Antitone g := fun i j ij => survey_mono ds N (fun a => decr (Nat.add_le_add_right (Nat.mul_le_mul_left d ij) _))
    have term (i : ℕ) : survey ds N (fun a => f (d*i+a)) ≤ 2^ds.length*g i := by
      apply ih _ (fun _ => pos _)
      exact fun i j h => decr (Nat.add_le_add_left h _)
    have u := sum_le_sum (s := range (N/d+1)) (fun i _ => term i)
    rw [← mul_sum] at u
    have dbl := mul_le_mul_of_nonneg_left (half_sum g gn ga (N/d+1)) (by positivity : 0 ≤ (2:ℝ)^ds.length)
    have eq (i : ℕ) : g (2*i)=survey ds N (fun a => f (2*(d*i+a))) := by
      apply survey_ext; intro a; congr 1; ring
    simp only [eq] at dbl
    simp only [survey,List.length_cons,pow_succ]
    linarith only [u,dbl]

def indicator (N a : ℕ) : ℝ := if a ≤ N then 1 else 0

theorem pow_increment {v w : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (w0 : 0 ≤ w) (k : ℕ) :
    (v+w)^k+1 ≤ v^k+(1+w)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_left ih v0
    have e : 1 ≤ (1+w)^k := one_le_pow₀ (by linarith) 
    have b := mul_nonneg (sub_nonneg.mpr v1) (sub_nonneg.mpr e)
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg v0 w0) (add_le_add_left v1 w) k) w0
    simp only [pow_succ]
    nlinarith only [a,b,c]

theorem count_feasible (ws : List ℕ) (k N : ℕ) (hp : 0<N) :
    survey ws N (indicator N) ≤ 2^(k+ws.length)*survey ws N (shape k N) := by
  have np : (0:ℝ)<N := by exact_mod_cast hp
  have non (a : ℕ) : 0 ≤ indicator N a := by unfold indicator; split <;> norm_num
  have ant : Antitone (indicator N) := by
    intro a b h; unfold indicator; split_ifs <;> first | omega | norm_num
  have half := halve ws N (indicator N) non ant
  have point (a : ℕ) : indicator N (2*a) ≤ 2^k*shape k N a := by
    by_cases h : 2*a ≤ N
    · have av : a ≤ N := by omega
      simp only [indicator,shape,if_pos h,if_pos av,← mul_pow]
      apply one_le_pow₀
      have hb : 2*(a:ℝ) ≤ N := by exact_mod_cast h
      have q : (a:ℝ)/N ≤ 1/2 := (div_le_iff₀ np).mpr (by linarith only [hb])
      linarith only [q]
    · rw [indicator,if_neg h]
      apply mul_nonneg (by positivity)
      unfold shape
      split_ifs with av
      · exact pow_nonneg (sub_nonneg.mpr ((div_le_one np).mpr (by exact_mod_cast av))) k
      · exact le_rfl
  have z := survey_mono ws N point
  rw [survey_scale] at z
  have w := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (2:ℝ)^ws.length)
  rw [pow_add]; linarith only [half,w]

theorem shape_error (hs ls : List ℕ) (N : ℕ) (hp : 0<N) (pos : ∀ d∈hs,0<d) (pos' : ∀ d∈ls,0<d) :
    let M := survey hs N (shape ls.length N)
    let A := (ways (hs++ls) N:ℝ)*unit ls N
    M ≤ A ∧ A ≤ (1+2^(ls.length+hs.length)*((1+(ls.sum:ℝ)/N)^ls.length-1))*M := by
  let k := ls.length
  let w := (ls.sum:ℝ)/N
  let e := (1+w)^k-1
  have np : (0:ℝ)<N := by exact_mod_cast hp
  have w0 : 0 ≤ w := by dsimp [w]; positivity
  have ep : 0 ≤ e := sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1+w))
  have points (a : ℕ) : shape k N a ≤ normSlice ls N a ∧ normSlice ls N a ≤ shape k N a+e*indicator N a := by
    by_cases fit : a ≤ N
    · obtain ⟨lo,up⟩ := point_volume ls N a hp fit pos'
      have zero := sub_nonneg.mpr ((div_le_one np).mpr (by exact_mod_cast fit : (a:ℝ) ≤ N))
      have one := sub_le_self (1:ℝ) (by positivity : 0 ≤ (a:ℝ)/N)
      have bd := pow_increment zero one w0 k
      simp only [shape,indicator,if_pos fit,mul_one]
      exact ⟨lo,up.trans (by dsimp only [e,k,w] at *; linarith only [bd])⟩
    · simp [shape,indicator,normSlice,slice,fit]
  have lo := survey_mono hs N (fun a => (points a).1)
  have up := survey_mono hs N (fun a => (points a).2)
  rw [sum_slices hs ls N pos] at lo up
  rw [survey_add,survey_scale] at up
  have z := mul_le_mul_of_nonneg_left (count_feasible hs k N hp) ep
  dsimp only
  refine ⟨lo,?_⟩
  change _ ≤ (1+2^(k+hs.length)*e)*survey hs N (shape k N)
  linarith only [up,z]

theorem window_limit : Tendsto window atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n h
  have hn : n≠0 := (lt_of_lt_of_le (by positivity) h).ne'
  have hb := (Nat.le_log_iff_pow_le (by norm_num : 1<2) hn).2 h
  unfold window
  omega

theorem coarse_split {n : ℕ} (hn : 1<n) :
    (coarse n).card+(fine n).card=rank n ∧ core n=ways ((coarse n).toList++(fine n).toList) n := by
  have dis : Disjoint (coarse n) (fine n) := disjoint_filter_filter_not ..
  have cov : coarse n ∪ fine n=inner n := filter_union_filter_not_eq ..
  have nd : ((coarse n).toList++(fine n).toList).Nodup := by
    rw [List.nodup_append']; exact ⟨nodup_toList _,nodup_toList _,fun x hx hy => disjoint_left.mp dis (mem_toList.mp hx) (mem_toList.mp hy)⟩
  have eq : ((coarse n).toList++(fine n).toList).toFinset=inner n := by simp [cov]
  have pos (d : ℕ) (h : d∈(coarse n).toList++(fine n).toList) : 0<d :=
    Nat.pos_of_mem_divisors (inner_allow (eq ▸ List.mem_toFinset.mpr h))
  refine ⟨by rw [← card_union_of_disjoint dis,cov];rfl,?_⟩
  rw [ways_eq _ nd pos,eq,core,count_eq n hn,Nat.add_sub_cancel]

theorem mixed_exact_bounds {n : ℕ} (hn : 1<n) :
    let k := (fine n).card
    let w := ((fine n).toList.sum:ℝ)/n
    1 ≤ (number n:ℝ)/mixedTerm n ∧
      (number n:ℝ)/mixedTerm n ≤ 1+2^(rank n)*((1+w)^k-1) := by
  dsimp only
  let H := (coarse n).toList
  let L := (fine n).toList
  let k := (fine n).card
  let w := (L.sum:ℝ)/n
  let e := (2:ℝ)^(rank n)*((1+w)^k-1)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have pos {s : Finset ℕ} (sub : s ⊆ inner n) (d : ℕ) (hd : d∈s.toList) :=
    Nat.pos_of_mem_divisors (inner_allow (sub (mem_toList.mp hd)))
  have hpos := pos (filter_subset (fun d => n<window n*d) (inner n))
  have lpos := pos (filter_subset (fun d => ¬n<window n*d) (inner n))
  have lp : 0<L.prod := List.prod_pos lpos
  have U : 0<unit L n := by unfold unit; positivity
  have M : 0 ≤ survey H n (shape k n) := survey_nonneg H n (by
    intro a; unfold shape; split_ifs with fa
    · exact pow_nonneg (sub_nonneg.mpr ((div_le_one np).mpr (by exact_mod_cast fa))) k
    · exact le_rfl)
  have mix : 0 < mixedTerm n := by change 0<1+survey H n (shape k n)/unit L n; positivity
  have ep : 0 ≤ e := by
    dsimp only [e]; apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr (one_le_pow₀ (by dsimp only [w]; linarith only [show 0 ≤ (L.sum:ℝ)/n by positivity]))
  have z := shape_error H L n (by omega) hpos lpos
  obtain ⟨cards,cor⟩ := coarse_split hn
  change core n=ways (H++L) n at cor
  rw [← cor] at z
  have len : L.length+H.length=rank n := by simpa [L,H,Nat.add_comm] using cards
  dsimp only at z
  rw [len,show L.length=k from length_toList _] at z
  change survey H n (shape k n) ≤ (core n:ℝ)*unit L n ∧ (core n:ℝ)*unit L n ≤ (1+e)*survey H n (shape k n) at z
  have rat := (div_le_iff₀ U).mpr z.1
  have top := (le_div_iff₀ U).mpr z.2
  have eq : number n=core n+1 := by rw [core,count_eq n hn]; omega
  rw [eq,Nat.cast_add,Nat.cast_one,le_div_iff₀ mix,div_le_iff₀ mix]
  change 1*(1+survey H n (shape k n)/unit L n) ≤ _ ∧ _ ≤ (1+e)*(1+survey H n (shape k n)/unit L n)
  rw [mul_div_assoc] at top
  constructor <;> linarith only [rat,top,ep]

theorem fine_mesh {n : ℕ} (hn : 1<n) :
    (fine n).card*((fine n).toList.sum:ℝ)/n ≤ ((tau n:ℝ)+1)^2/window n := by
  let k := (fine n).card
  have dims := (coarse_split hn).1
  have d := rank_card hn
  have kt : (k:ℝ) ≤ tau n+1 := by exact_mod_cast (show k ≤ tau n+1 by dsimp [k,tau]; omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have wp : (0:ℝ)<window n := by exact_mod_cast (show 0<window n by dsimp [window]; omega)
  have pts (a : ℕ) (ha : a∈fine n) : (window n:ℝ)*a ≤ n := by exact_mod_cast le_of_not_gt (mem_filter.mp ha).2
  have sum := sum_le_sum pts
  rw [← mul_sum,sum_const,nsmul_eq_mul] at sum
  have scale := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℝ) k)
  have lim := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) kt 2) np.le
  rw [sum_toList,Nat.cast_sum,div_le_div_iff₀ np wp]
  change ((k:ℝ)*_)*_ ≤ _
  change _ ≤ (k:ℝ)*((k:ℝ)*n) at scale
  nlinarith only [scale,lim]

theorem mixed_accuracy {n : ℕ} (hn : 1<n) (big : 4 ≤ window n) (useMix : (budget n)^2 ≤ window n) :
    1 ≤ (number n:ℝ)/mixedTerm n ∧ (number n:ℝ)/mixedTerm n ≤ 1+2/Real.sqrt (window n) := by
  let k := (fine n).card
  let w := ((fine n).toList.sum:ℝ)/n
  let W := (window n:ℝ)
  let B := (budget n:ℝ)
  let A := (2:ℝ)^(rank n)
  let v := (k:ℝ)*w
  have Wp : 0<W := by dsimp [W]; exact_mod_cast (show 0<window n by omega)
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have sq := Real.sq_sqrt Wp.le
  have root : 0<Real.sqrt W := Real.sqrt_pos.mpr Wp
  have two : 2 ≤ Real.sqrt W := by
    have h : 4 ≤ W := by dsimp only [W]; exact_mod_cast big
    nlinarith only [h,sq,root]
  have pay : B ≤ Real.sqrt W := by
    have h : (budget n:ℝ)^2 ≤ window n := by exact_mod_cast useMix
    change B^2 ≤ W at h
    nlinarith only [h,sq,B0,root]
  have frac : B/W ≤ 1/Real.sqrt W := (div_le_div_iff₀ Wp root).mpr (by
    have h := mul_le_mul_of_nonneg_right pay root.le
    nlinarith only [h,sq])
  have oneA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have v0 : 0 ≤ v := by dsimp [v,w]; positivity
  have r := rank_card hn
  have powDom : A ≤ (2:ℝ)^(tau n) := pow_le_pow_right₀ (by norm_num) (by dsimp [tau]; omega)
  have f : v ≤ ((tau n:ℝ)+1)^2/W := by
    rw [show v=(fine n).card*((fine n).toList.sum:ℝ)/n by dsimp [v,k,w]; ring]
    exact fine_mesh hn
  have av : A*v ≤ 1/Real.sqrt W := by
    have h := mul_le_mul powDom f v0 (by positivity)
    apply h.trans (le_trans (le_of_eq ?_) frac)
    dsimp only [B,budget]; push_cast; ring
  have vp := mul_le_mul_of_nonneg_right oneA v0
  have vh : v ≤ 1/2 := by
    have div := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) two
    linarith only [vp,av,div]
  have ev := Real.exp_bound_div_one_sub_of_interval v0 (by linarith : v<1)
  have gap : Real.exp v ≤ 1+2*v := ev.trans ((div_le_iff₀ (by linarith : 0<1-v)).mpr (by
    nlinarith only [mul_nonneg v0 (show 0 ≤ 1-2*v by linarith)]))
  have base := pow_le_pow_left₀ (by dsimp [w]; positivity : 0 ≤ 1+w)
    (by rw [add_comm]; exact Real.add_one_le_exp w : 1+w ≤ Real.exp w) k
  rw [← Real.exp_nat_mul] at base
  change _ ≤ Real.exp v at base
  have err := mul_le_mul_of_nonneg_left (base.trans gap) (le_trans zero_le_one oneA)
  obtain ⟨lo,up⟩ := mixed_exact_bounds hn
  change _ ≤ 1+A*((1+w)^k-1) at up
  refine ⟨lo,?_⟩
  change _ ≤ 1+2/Real.sqrt W
  simp only [div_eq_mul_inv,one_mul] at av up ⊢
  nlinarith only [up,err,av]

theorem all_n_asymptotic : Tendsto (fun n => (number n:ℝ)/estimate n) atTop (𝓝 1) := by
  have W := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp window_limit)
  have error : Tendsto (fun n => 2/Real.sqrt (window n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_inv_atTop_zero.comp W)
  apply Metric.tendsto_nhds.mpr
  intro eps ep
  have event := Metric.tendsto_nhds.mp partition_asymptotic eps ep
  obtain ⟨t,valid⟩ := eventually_atTop.mp (eventually_comap.mp event)
  let P := (2^t*(t+1)^2)^2
  filter_upwards [window_limit.eventually_ge_atTop P,window_limit.eventually_ge_atTop 4,
     error.eventually_lt_const ep,eventually_ge_atTop 2] with n wp w4 er hn
  unfold estimate
  split_ifs with h
  · obtain ⟨lo,up⟩ := mixed_accuracy (by omega) w4 h
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith only [up,er]
  · have reach : t ≤ tau n := by
      by_contra! bad
      have b : budget n ≤ 2^t*(t+1)^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) bad.le) (Nat.pow_le_pow_left (by omega) 2)
      exact h ((Nat.pow_le_pow_left b 2).trans wp)
    exact valid (tau n) reach n rfl
end
end OMA.S_mo_187699

open OMA.S_mo_187699 in
theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  refine ⟨?_,exact_count,uniform_log,partition_asymptotic,all_n_asymptotic⟩
  rw [no_ones 1 (by decide)]
  simp
