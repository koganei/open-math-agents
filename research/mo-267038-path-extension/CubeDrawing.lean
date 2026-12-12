import PlanarCube
namespace PathExtension.PlanarCube.Drawing

abbrev V := Fin 10
abbrev E := Fin 13
abbrev D := Fin 6
abbrev Pt := ℝ × ℝ

def xy : V → ℤ × ℤ := ![(3,0),(1,-4),(-3,-6),(-1,-2),(-1,-4),(-3,0),(1,-2),(3,-6),(-5,0),(5,0)]
def edge : E → V × V := ![(0,6),(0,7),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(8,5),(0,9)]
def normal : D → ℤ × ℤ := ![(-2,-1),(1,-2),(2,-1),(0,1),(2,0),(1,2)]

theorem cube_edges : ∀ i j : Fin 4,(∃ e,edge e=(Fin.castLE (by decide : 4≤10) i,⟨j.val+4,by omega⟩)) ↔ inside i j := by
  unfold inside adjacent
  decide +kernel

theorem boundary_wires : edge 11=(8,5) ∧ edge 12=(0,9) := by decide +kernel

def projectZ (d : D) (v : V) := (normal d).1*(xy v).1+(normal d).2*(xy v).2
def point (v : V) : Pt := ((xy v).1,(xy v).2)
def project (d : D) (p : Pt) := (normal d).1*p.1+(normal d).2*p.2
def mix (a b t : ℝ) := (1-t)*a+t*b
def along (e : E) (t : ℝ) : Pt := (mix (point (edge e).1).1 (point (edge e).2).1 t,
  mix (point (edge e).1).2 (point (edge e).2).2 t)

theorem projected_vertex (d : D) (v : V) : project d (point v)=(projectZ d v : ℝ) := by
  push_cast [project,point,projectZ]
  rfl

theorem projected_edge (d : D) (e : E) (t : ℝ) :
    project d (along e t)=mix (projectZ d (edge e).1) (projectZ d (edge e).2) t := by
  simp [along,point,project,projectZ,mix]
  ring

def before (d : D) (e f : E) :=
  max (projectZ d (edge e).1) (projectZ d (edge e).2)≤ min (projectZ d (edge f).1) (projectZ d (edge f).2) ∧
  projectZ d (edge e).1≠ projectZ d (edge e).2

instance (d : D) (e f : E) : Decidable (before d e f) := by unfold before; infer_instance

theorem edge_axes : ∀ e f : E,e≠f → ∃ d : D,before d e f ∨ before d f e := by decide +kernel

theorem vertex_axes : ∀ (e : E) (v : V), v≠(edge e).1 → v≠(edge e).2 → ∃ d : D,
    projectZ d v< min (projectZ d (edge e).1) (projectZ d (edge e).2) ∨
    max (projectZ d (edge e).1) (projectZ d (edge e).2)< projectZ d v := by decide +kernel

theorem bounds (a b t : ℝ) (lo : 0≤t) (hi : t≤1) : min a b≤ mix a b t ∧ mix a b t≤ max a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    unfold mix
    constructor <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h]
    unfold mix
    constructor <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]

theorem strict_max {a b t : ℝ} (ne : a≠b) (lo : 0<t) (hi : t<1) : mix a b t< max a b := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [max_eq_right h.le]
    unfold mix
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr h)]
  · rw [max_eq_left h.le]
    unfold mix
    nlinarith [mul_pos lo (sub_pos.mpr h)]

theorem before_lt {d : D} {e f : E} (h : before d e f) {t u : ℝ} (lo : 0<t) (hi : t<1) (lu : 0≤u) (hu : u≤1) :
    project d (along e t)<project d (along f u) := by
  rw [projected_edge,projected_edge]
  have gap : max (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2)≤
      min (projectZ d (edge f).1 : ℝ) (projectZ d (edge f).2) := by exact_mod_cast h.1
  exact (strict_max (by exact_mod_cast h.2) lo hi).trans_le (gap.trans (bounds _ _ u lu hu).1)

theorem no_crossing {e f : E} (ne : e≠f) {t u : ℝ} (lt : 0<t) (ht : t<1) (lu : 0<u) (hu : u<1) :
    along e t≠along f u := by
  obtain ⟨d,h|h⟩ := edge_axes e f ne
  · exact fun eq => (before_lt h lt ht lu.le hu.le).ne (congrArg (project d) eq)
  · exact fun eq => (before_lt h lu hu lt.le ht.le).ne (congrArg (project d) eq.symm)

theorem no_foreign_vertex {e : E} {v : V} (a : v≠(edge e).1) (b : v≠(edge e).2) {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    point v≠along e t := by
  obtain ⟨d,h⟩ := vertex_axes e v a b
  intro eq
  have proj := congrArg (project d) eq
  rw [projected_vertex,projected_edge] at proj
  have range := bounds (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2) t lo hi
  rcases h with h|h
  · have low : (projectZ d v : ℝ)< min (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2) := by exact_mod_cast h
    exact (low.trans_le range.1).ne proj
  · have high : max (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2)< projectZ d v := by exact_mod_cast h
    exact (range.2.trans_lt high).ne proj.symm

theorem vertices_injective : Function.Injective point := by
  intro v w h
  have eq : xy v = xy w := by
    apply Prod.ext
    · have := congrArg Prod.fst h
      change ((xy v).1 : ℝ)=((xy w).1 : ℝ) at this
      exact_mod_cast this
    · have := congrArg Prod.snd h
      change ((xy v).2 : ℝ)=((xy w).2 : ℝ) at this
      exact_mod_cast this
  exact (show ∀ v w : V,xy v=xy w → v=w from by decide +kernel) v w eq

/-- The two external attachment sites are at the ends of one line, and the rest of
the cube lies strictly inside the corresponding vertical strip. -/
theorem ports_on_boundary : xy 8=(-5,0) ∧ xy 9=(5,0) ∧
    ∀ v : V,v≠8 → v≠9 → -5<(xy v).1 ∧ (xy v).1<5 ∧ -6≤(xy v).2 ∧ (xy v).2≤0 := by decide +kernel

end PathExtension.PlanarCube.Drawing
#print axioms PathExtension.PlanarCube.Drawing.no_crossing
#print axioms PathExtension.PlanarCube.Drawing.no_foreign_vertex
