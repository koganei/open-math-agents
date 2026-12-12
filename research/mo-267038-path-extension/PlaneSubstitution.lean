import CubeInterior
namespace PathExtension.PlanarCube.Plane
open Drawing Set Metric
noncomputable section

/-- The plane realizes the vertices and the open interiors of all graph edges injectively. -/
structure Embedding (Vt Ed : Type*) (ends : Ed → Vt × Vt) where
  vertex : Vt → ℂ
  arc : Ed → ℝ → ℂ
  continuous : ∀ e, Continuous (arc e)
  start : ∀ e,arc e 0 = vertex (ends e).1
  finish : ∀ e,arc e 1 = vertex (ends e).2
  faithful : Function.Injective (Sum.elim vertex (fun p : Ed × Time => arc p.1 p.2))

structure Straight (Vt Ed : Type*) (ends : Ed → Vt × Vt) where
  point : Vt → ℂ
  injective : Function.Injective point
  distinct : ∀ e,(ends e).1 ≠ (ends e).2
  noVertex : ∀ e v,point v ∉ core (point (ends e).1) (point (ends e).2)
  noCross : ∀ e f,e ≠ f → Disjoint (core (point (ends e).1) (point (ends e).2))
                                     (track (point (ends f).1) (point (ends f).2))

theorem glue_injective {Vt Ed X : Type*} {K : Ed → Type*} (vertex : Vt → X)
    (privatePoint : (e : Ed) → K e → X) (U : Ed → Set X)
    (inj : Function.Injective vertex) (each : ∀ e,Function.Injective (privatePoint e))
    (lands : ∀ e k,privatePoint e k ∈ U e) (avoid : ∀ e v,vertex v ∉ U e)
    (apart : ∀ e f,e≠f → Disjoint (U e) (U f)) :
    Function.Injective (Sum.elim vertex (fun p : Sigma K => privatePoint p.1 p.2)) := by
  rintro (v|⟨e,k⟩) (w|⟨f,l⟩) eq
  · exact congrArg Sum.inl (inj eq)
  · change vertex v=privatePoint f l at eq
    exact (avoid f v (eq.symm ▸ lands f l)).elim
  · change privatePoint e k=vertex w at eq
    exact (avoid e w (eq ▸ lands e k)).elim
  · by_cases h : e=f
    · subst f
      obtain rfl := each e eq
      rfl
    · change privatePoint e k=privatePoint f l at eq
      exact (Set.disjoint_left.mp (apart e f h) (lands e k) (eq.symm ▸ lands f l)).elim

abbrev NewVertex (Vt M : Type*) := Vt ⊕ (M × Fin 8)
abbrev NewEdge (P M : Type*) := P ⊕ (M × Drawing.E)

def endpoint {Vt P M : Type*} (ends : P ⊕ M → Vt × Vt) (m : M) (v : Drawing.V) : NewVertex Vt M :=
  if h : v.val<8 then .inr (m,⟨v.val,h⟩)
  else .inl (if v=8 then (ends (.inr m)).1 else (ends (.inr m)).2)

def newEnds {Vt P M : Type*} (ends : P ⊕ M → Vt × Vt) : NewEdge P M → NewVertex Vt M × NewVertex Vt M
  | .inl p => (.inl (ends (.inl p)).1,.inl (ends (.inl p)).2)
  | .inr (m,e) => (endpoint ends m (edge e).1,endpoint ends m (edge e).2)

def localCells {P M : Type*} : P ⊕ M → Type
  | .inl _ => Time
  | .inr _ => CubeCell

/-- The private cells of each source edge are disjoint by construction. -/
def cellsEquiv (Vt P M : Type*) :
    NewVertex Vt M ⊕ (NewEdge P M × Time) ≃ Vt ⊕ (Σ e : P ⊕ M,localCells e) where
  toFun
    | .inl (.inl v) => .inl v
    | .inl (.inr (m,i)) => .inr ⟨.inr m,.inl i⟩
    | .inr (.inl p,t) => .inr ⟨.inl p,t⟩
    | .inr (.inr (m,e),t) => .inr ⟨.inr m,.inr (e,t)⟩
  invFun
    | .inl v => .inl (.inl v)
    | .inr ⟨.inl p,t⟩ => .inr (.inl p,t)
    | .inr ⟨.inr m,.inl i⟩ => .inl (.inr (m,i))
    | .inr ⟨.inr m,.inr (e,t)⟩ => .inr (.inr (m,e),t)
  left_inv x := by rcases x with (v|⟨m,i⟩)|⟨p|⟨m,e⟩,t⟩ <;> rfl
  right_inv x := by
    rcases x with v|⟨p|m,k⟩
    · rfl
    · rfl
    · rcases k with i|⟨e,t⟩ <;> rfl

theorem axis_injective {a b : ℂ} (ab : a≠b) : Function.Injective (axis a b) := by
  intro x y eq
  exact Complex.ofReal_injective (mul_left_cancel₀ (sub_ne_zero.mpr ab.symm) (add_left_cancel eq))

theorem axis_ends (a b : ℂ) : axis a b (-(1/2))=a ∧ axis a b (1/2)=b := by
  push_cast [axis,center]
  constructor <;> ring

/-- Replace any chosen edges of a finite straight-line plane graph by independent
open-cube gadgets. The plane embedding includes every connector, edge interior and vertex. -/
theorem insert_cubes {Vt P M : Type*} [Finite Vt] [Finite P] [Finite M]
    (ends : P ⊕ M → Vt × Vt) (d : Straight Vt (P ⊕ M) ends) :
    Nonempty (Embedding (NewVertex Vt M) (NewEdge P M) (newEnds ends)) := by
  let a (e) := d.point (ends e).1
  let b (e) := d.point (ends e).2
  have diff (e) : a e ≠ b e := fun eq => d.distinct e (d.injective eq)
  let co (e) := core (a e) (b e)
  let tr (e) := track (a e) (b e)
  let mid (e) := center (a e) (b e)
  have incl (e) : co e ⊆ tr e := image_mono Ioo_subset_Icc_self
  have center_mem (e) : mid e ∈ co e := ⟨0,by norm_num,by simp [axis,mid]⟩
  obtain ⟨r,rpos,away,apart⟩ := disjoint_neighborhoods tr co d.point mid
    (fun e => closed_track _ _) incl center_mem d.noCross d.noVertex
  choose δ pos small room using fun e => choose_scale (a:=a e) (b:=b e) (rpos e)
  let U (e) := co e ∪ ball (mid e) (r e)
  let map (m : M) := chart (a (.inr m)) (b (.inr m)) (δ (.inr m))
  let loc : (e : P ⊕ M) → localCells e → ℂ
    | .inl p,t => axis (a (.inl p)) (b (.inl p)) (t.val-1/2)
    | .inr m,c => map m (cell c)
  have loc_inj (e) : Function.Injective (loc e) := by
    cases e with
    | inl p =>
      intro t u eq
      exact Subtype.ext (sub_left_inj.mp (axis_injective (diff (.inl p)) eq))
    | inr m => exact (chart_injective (diff (.inr m)) (pos _) (small _)).comp cell_injective
  have inside (e) (k) : loc e k ∈ U e := by
    cases e with
    | inl p =>
      exact Or.inl ⟨k.val-1/2,⟨by linarith [k.property.1],by linarith [k.property.2]⟩,rfl⟩
    | inr m => exact chart_cell (pos _) (small _) (room _) k
  let vpos : NewVertex Vt M → ℂ := Sum.elim d.point (fun p => map p.1 (point (inner p.2)))
  let arc : NewEdge P M → ℝ → ℂ
    | .inl p,t => axis (a (.inl p)) (b (.inl p)) (t-1/2)
    | .inr (m,e),t => map m (along e t)
  have meet (m : M) (v : Drawing.V) : map m (point v) = vpos (endpoint ends m v) := by
    by_cases h : v.val<8
    · simp [endpoint,h,vpos,inner]
    · have endpts := (show ∀ w : Drawing.V,¬w.val<8 → w=8 ∨ w=9 from by decide +kernel) v h
      rcases endpts with rfl|rfl
      · exact (chart_ports _ _ _).1
      · exact (chart_ports _ _ _).2
  refine ⟨⟨vpos,arc,?_,?_,?_,?_⟩⟩
  · rintro (p|⟨m,e⟩)
    · dsimp [arc,axis]; fun_prop
    · exact (chart_continuous ..).comp (along_continuous e)
  · rintro (p|⟨m,e⟩)
    · simpa [arc,newEnds,vpos,a,b] using (axis_ends (a (.inl p)) (b (.inl p))).1
    · change map m (along e 0)=vpos (endpoint ends m (edge e).1)
      rw [along_zero,meet]
  · rintro (p|⟨m,e⟩)
    · have half : (1:ℝ)-1/2=1/2 := by norm_num
      change axis (a (.inl p)) (b (.inl p)) (1-1/2)=b (.inl p)
      rw [half]
      exact (axis_ends _ _).2
    · change map m (along e 1)=vpos (endpoint ends m (edge e).2)
      rw [along_one,meet]
  · have allInj := (glue_injective d.point loc U d.injective loc_inj inside away apart).comp
      (cellsEquiv Vt P M).injective
    have same (x : NewVertex Vt M ⊕ (NewEdge P M × Time)) :
        Sum.elim vpos (fun p : NewEdge P M × Time => arc p.1 p.2) x =
        (Sum.elim d.point (fun p : Sigma (@localCells P M) => loc p.1 p.2)) (cellsEquiv Vt P M x) := by
      rcases x with (v|⟨m,i⟩)|⟨p|⟨m,e⟩,t⟩ <;> rfl
    intro i j h
    exact allInj ((same i).symm.trans (h.trans (same j)))

end
end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.insert_cubes

