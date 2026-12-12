import CubeDrawing
import PlaneNeighborhoods
namespace PathExtension.PlanarCube.Plane
open Drawing Set Metric
noncomputable section

def center (a b : ℂ) := (a+b)/2
def axis (a b : ℂ) (t : ℝ) := center a b + (b-a)*(t : ℂ)
def core (a b : ℂ) := axis a b '' Set.Ioo (-(1/2) : ℝ) (1/2)
def track (a b : ℂ) := axis a b '' Set.Icc (-(1/2) : ℝ) (1/2)
theorem closed_track (a b : ℂ) : IsClosed (track a b) := by
  apply IsCompact.isClosed
  apply isCompact_Icc.image
  unfold axis
  fun_prop

/-- Compress the center of the horizontal strip while keeping the external endpoints fixed. -/
def warp (δ x : ℝ) := δ*x + ((1/2-5*δ)/2) * (max (x-3) 0 - max (-x-3) 0)
theorem warp_strict {δ : ℝ} (pos : 0<δ) (small : δ<1/10) : StrictMono (warp δ) := by
  intro x y h
  have p : max (x-3) 0 ≤ max (y-3) 0 := max_le_max_right _ (by linarith)
  have q : max (-y-3) 0 ≤ max (-x-3) 0 := max_le_max_right _ (by linarith)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h pos)
    (mul_le_mul_of_nonneg_left (sub_le_sub p q) (by linarith))
theorem warp_inner (δ x : ℝ) (hx : |x|≤3) : warp δ x=δ*x := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  simp [warp,max_eq_right (show x-3≤0 by linarith),max_eq_right (show -x-3≤0 by linarith)]
theorem warp_left (δ : ℝ) : warp δ (-5) = -(1/2) := by norm_num [warp]; ring
theorem warp_right (δ : ℝ) : warp δ 5 = 1/2 := by norm_num [warp]; ring

def chart (a b : ℂ) (δ : ℝ) (p : Pt) :=
  center a b + (b-a) * (⟨warp δ p.1,δ*p.2⟩ : ℂ)
theorem chart_continuous (a b : ℂ) (δ : ℝ) : Continuous (chart a b δ) := by
  have mk (x y : ℝ) : (⟨x,y⟩ : ℂ) = (x:ℂ)+(y:ℂ)*Complex.I := (Complex.re_add_im _).symm
  unfold chart warp
  simp_rw [mk]
  fun_prop
theorem chart_injective {a b : ℂ} (ab : a≠b) {δ : ℝ} (pos : 0<δ) (small : δ<1/10) :
    Function.Injective (chart a b δ) := by
  intro p q eq
  have tmp := mul_left_cancel₀ (sub_ne_zero.mpr ab.symm) (add_left_cancel eq)
  exact Prod.ext ((warp_strict pos small).injective (congrArg Complex.re tmp))
    (mul_left_cancel₀ pos.ne' (congrArg Complex.im tmp))
theorem chart_axis (a b : ℂ) (δ x : ℝ) : chart a b δ (x,0)=axis a b (warp δ x) := by
  simp [chart,axis]
  exact Or.inl rfl
theorem chart_ports (a b : ℂ) (δ : ℝ) :
    chart a b δ (point 8)=a ∧ chart a b δ (point 9)=b := by
  change chart a b δ ((-5 : ℤ), (0 : ℤ))=a ∧ chart a b δ ((5 : ℤ),(0 : ℤ))=b
  push_cast
  rw [chart_axis,chart_axis,warp_left,warp_right]
  push_cast [axis,center]
  constructor <;> ring

theorem inner_bound {a b : ℂ} {δ r : ℝ} (pos : 0<δ) (room : ‖b-a‖*(9*δ)<r)
    (p : Pt) (x : |p.1| ≤ 3) (y : |p.2| ≤ 6) :
    chart a b δ p ∈ ball (center a b) r := by
  rw [mem_ball,dist_eq_norm,chart,add_sub_cancel_left,norm_mul,warp_inner _ _ x]
  apply lt_of_le_of_lt _ room
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |δ*p.1| + |δ*p.2| ≤ 9*δ
  rw [abs_mul,abs_mul,abs_of_pos pos]
  linarith only [mul_le_mul_of_nonneg_left x pos.le,mul_le_mul_of_nonneg_left y pos.le]

theorem axis_inside {a b : ℂ} {δ x : ℝ} (pos : 0<δ) (small : δ<1/10)
    (lo : -5<x) (hi : x<5) : chart a b δ (x,0) ∈ core a b := by
  rw [chart_axis]
  exact ⟨warp δ x,⟨(warp_left δ) ▸ warp_strict pos small lo,
                    (warp_right δ) ▸ warp_strict pos small hi⟩,rfl⟩

theorem choose_scale {a b : ℂ} {r : ℝ} (positive : 0<r) :
    ∃ δ : ℝ, 0<δ ∧ δ<1/10 ∧ ‖b-a‖*(9*δ)<r := by
  let K := ‖b-a‖
  have kp : 0<K+1 := by dsimp [K]; positivity
  let δ := min (1/20 : ℝ) (r/(20*(K+1)))
  have pos : 0<δ := lt_min (by norm_num) (div_pos positive (mul_pos (by norm_num) kp))
  have small : δ≤1/20 := min_le_left _ _
  have bound := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<20) kp)).mp (min_le_right (1/20 : ℝ) (r/(20*(K+1))))
  change δ*(20*(K+1)) ≤ r at bound
  refine ⟨δ,pos,by linarith,?_⟩
  change K*(9*δ)<r
  have kn : 0≤K := norm_nonneg _
  nlinarith [mul_nonneg kn pos.le]

end
end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.chart_injective

