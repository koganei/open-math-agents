import CubeChart
namespace PathExtension.PlanarCube.Plane
open Drawing Set Metric
noncomputable section

abbrev Time := Set.Ioo (0:ℝ) 1
abbrev CubeCell := Fin 8 ⊕ (E × Time)
def inner (i : Fin 8) : V := ⟨i,by omega⟩
def cell : CubeCell → Pt
  | .inl i => point (inner i)
  | .inr (e,t) => along e t

theorem along_zero (e : E) : along e 0=point (edge e).1 := by simp [along,mix]
theorem along_one (e : E) : along e 1=point (edge e).2 := by simp [along,mix]
theorem along_continuous (e : E) : Continuous (along e) := by unfold along mix; fun_prop

theorem along_injective (e : E) : Function.Injective (along e) := by
  have certificate : ∀ f : E,∃ d : D,projectZ d (edge f).1 ≠ projectZ d (edge f).2 := by decide +kernel
  obtain ⟨d,diff⟩ := certificate e
  have rd : (projectZ d (edge e).1:ℝ) ≠ (projectZ d (edge e).2:ℝ) := by exact_mod_cast diff
  intro t u eq
  have same := congrArg (project d) eq
  rw [projected_edge,projected_edge] at same
  unfold mix at same
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t-u)*((projectZ d (edge e).2:ℝ)-(projectZ d (edge e).1:ℝ))=0 by linarith only [same])).resolve_right
  exact sub_ne_zero.mpr rd.symm

theorem vertex_off_open (v : V) (e : E) (t : Time) : point v ≠ along e t := by
  by_cases h : v=(edge e).1
  · rw [h,←along_zero]
    exact fun eq => t.property.1.ne (along_injective e eq)
  by_cases h' : v=(edge e).2
  · rw [h',←along_one]
    exact fun eq => t.property.2.ne' (along_injective e eq)
  exact no_foreign_vertex h h' t.property.1.le t.property.2.le

theorem cell_injective : Function.Injective cell := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext (congrArg (fun v : Fin 10 => v.val) (vertices_injective eq)))
    | inr p => exact (vertex_off_open (inner i) p.1 p.2 eq).elim
  | inr p =>
    cases y with
    | inl i => exact (vertex_off_open (inner i) p.1 p.2 eq.symm).elim
    | inr q =>
      obtain ⟨e,t⟩ := p
      obtain ⟨f,u⟩ := q
      by_cases h : e=f
      · subst f
        obtain rfl := Subtype.ext (along_injective e eq)
        rfl
      · exact (no_crossing h t.property.1 t.property.2 u.property.1 u.property.2 eq).elim

theorem vertex_box (v : Fin 8) : |(point (inner v)).1|≤3 ∧ |(point (inner v)).2|≤6 := by
  have h : ∀ w : Fin 8, |(xy (inner w)).1|≤3 ∧ |(xy (inner w)).2|≤6 := by decide +kernel
  simp only [point]
  exact_mod_cast h v

theorem mix_abs_le {a b B t : ℝ} (ha : |a|≤B) (hb : |b|≤B) (lo : 0≤t) (hi : t≤1) :
    |mix a b t|≤B := by
  have range := bounds a b t lo hi
  rw [abs_le] at *
  exact ⟨(le_min ha.1 hb.1).trans range.1,range.2.trans (max_le ha.2 hb.2)⟩

theorem cell_location (c : CubeCell) :
    (|(cell c).1|≤3 ∧ |(cell c).2|≤6) ∨ ((cell c).2=0 ∧ -5<(cell c).1 ∧ (cell c).1<5) := by
  cases c with
  | inl v => exact Or.inl (vertex_box v)
  | inr p =>
    obtain ⟨e,t⟩ := p
    have lo := t.property.1
    have hi := t.property.2
    by_cases h : e.val<11
    · have cert : ∀ f : E,f.val<11 → (edge f).1.val<8 ∧ (edge f).2.val<8 := by decide +kernel
      obtain ⟨u,v⟩ := cert e h
      have a := vertex_box ⟨_,u⟩
      have b := vertex_box ⟨_,v⟩
      exact Or.inl ⟨mix_abs_le a.1 b.1 lo.le hi.le,mix_abs_le a.2 b.2 lo.le hi.le⟩
    · have choices := (show ∀ f : E, ¬ f.val<11 → f=11 ∨ f=12 from by decide +kernel) e h
      have c0 : xy 0=(3,0) := by decide +kernel
      have c5 : xy 5=(-3,0) := by decide +kernel
      have c8 : xy 8=(-5,0) := by decide +kernel
      have c9 : xy 9=(5,0) := by decide +kernel
      right
      rcases choices with rfl|rfl
      all_goals
        simp only [cell,along,boundary_wires.1,boundary_wires.2,point]
        norm_num [c0,c5,c8,c9,mix]
        constructor <;> linarith

theorem chart_cell {a b : ℂ} {δ r : ℝ} (pos : 0<δ) (small : δ<1/10)
    (room : ‖b-a‖*(9*δ)<r) (c : CubeCell) : chart a b δ (cell c) ∈ core a b ∪ ball (center a b) r := by
  rcases cell_location c with h|⟨h,lo,hi⟩
  · exact Or.inr (inner_bound pos room _ h.1 h.2)
  · left
    have eq : cell c=((cell c).1,0) := Prod.ext rfl h
    exact (congrArg (chart a b δ) eq).symm ▸ axis_inside pos small lo hi

end
end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.cell_injective
#print axioms PathExtension.PlanarCube.Plane.chart_cell

