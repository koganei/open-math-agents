import OfficialGraphFacts
namespace PathExtension.PlanarCube

abbrev Spin := Fin 3
abbrev Face := Fin 4 → Fin 4 → Spin

/-- The cube is K(4,4) with the diagonal matching removed. Its two terminals
are the ends of the additional deleted edge (0,1). -/
def adjacent (i j : Fin 4) := i≠j
def hole (i j : Fin 4) : Bool := i==0 && j==1
def inside (i j : Fin 4) := adjacent i j ∧ hole i j=false

def nbr (i : Fin 4) : Fin 3 → Fin 4 :=
  ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] i

def rank (i j : Fin 4) : Fin 3 :=
  ![![0,0,1,2],![0,0,1,2],![0,1,0,2],![0,1,2,0]] i j

theorem nbr_rank : ∀ i j : Fin 4,i≠j → nbr i (rank i j)=j := by decide +kernel
theorem rank_nbr : ∀ (i : Fin 4) (t : Fin 3),rank i (nbr i t)=t := by decide +kernel
theorem nbr_ne : ∀ (i : Fin 4) (t : Fin 3), i≠nbr i t := by decide +kernel

def fill (p : Face) (c : Spin) (i j : Fin 4) := if hole i j then c else p i j

def cols (p : Face) (r : Spin) : Prop :=
  ∀ j,distinct (fun s => fill p r (nbr j s) j)

def legal (p : Face) (l r : Spin) :=
  (∀ i,distinct (fun s => fill p l i (nbr i s))) ∧ cols p r

def pin (k : Spin) : Tile 4 :=
  ![⟨1,0,2,3⟩,⟨1,2,0,3⟩,⟨0,2,1,3⟩] k

def marked (p : Face) (k : Spin) := ∀ s : Fin 3,p (leg (pin k) s).1 (leg (pin k) s).2=s

theorem pin_inside : ∀ k s : Fin 3, inside (leg (pin k) s).1 (leg (pin k) s).2 := by
  unfold inside adjacent; decide +kernel

theorem pin_vertices : ∀ k : Spin,(pin k).left≠(pin k).leftEnd ∧ (pin k).right≠(pin k).rightEnd := by
  decide +kernel

def matrix (a b c d : Fin 6) : Face := fun i j => permRow (![a,b,c,d] i) (rank i j)

def codes (k : Spin) : Fin 4 → Fin 6 := ![![0,1,5,3],![3,4,2,1],![4,3,0,4]] k

def sample (k : Spin) : Face := matrix (codes k 0) (codes k 1) (codes k 2) (codes k 3)

instance (p : Face) (r : Spin) : Decidable (cols p r) := by unfold cols; infer_instance
instance (p : Face) (k : Spin) : Decidable (marked p k) := by unfold marked; infer_instance
instance (p : Face) (l r : Spin) : Decidable (legal p l r) := by unfold legal; infer_instance

theorem construct : ∀ k : Spin,legal (sample k) k k ∧ marked (sample k) k := by decide +kernel

/- The finite certificate classifies four row permutations. Testing the right port separately
also establishes that every coloring of the open cube gives the two terminals the same color. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem certificate : ∀ (a b c d : Fin 6) (r : Spin),cols (matrix a b c d) r →
    r=matrix a b c d 0 1 ∧ ∀ k : Spin, marked (matrix a b c d) k →
      r=k ∧ a=codes k 0 ∧ b=codes k 1 ∧ c=codes k 2 ∧ d=codes k 3 := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem classify {p : Face} {l r : Spin} (h : legal p l r) :
    ∃ a b c d : Fin 6, ∀ i j, i≠j → fill p l i j=matrix a b c d i j := by
  obtain ⟨a,ha⟩ := classify_row _ (h.1 0)
  obtain ⟨b,hb⟩ := classify_row _ (h.1 1)
  obtain ⟨c,hc⟩ := classify_row _ (h.1 2)
  obtain ⟨d,hd⟩ := classify_row _ (h.1 3)
  refine ⟨a,b,c,d,?_⟩
  intro i j ne
  rw [←nbr_rank i j ne]
  unfold matrix
  rw [rank_nbr]
  fin_cases i
  · exact congrFun ha _
  · exact congrFun hb _
  · exact congrFun hc _
  · exact congrFun hd _

theorem recover {p : Face} {l r : Spin} (h : legal p l r) :
    l=r ∧ ∀ k, marked p k → l=k ∧ ∀ i j,inside i j → p i j=sample k i j := by
  obtain ⟨a,b,c,d,eq⟩ := classify h
  have eqIn (i j) (hi : inside i j) : p i j=matrix a b c d i j := by
    simpa [fill,hi.2] using eq i j hi.1
  have ports : l=matrix a b c d 0 1 := eq 0 1 (by decide)
  have col : cols (matrix a b c d) r := by
    intro j
    have aligned (s : Fin 3) : fill (matrix a b c d) r (nbr j s) j=fill p r (nbr j s) j := by
      cases e : hole (nbr j s) j with
      | true => simp [fill,e]
      | false => simp [fill,e,eqIn _ _ ⟨(nbr_ne j s).symm,e⟩]
    simpa only [aligned] using h.2 j
  obtain ⟨right,each⟩ := certificate a b c d r col
  refine ⟨ports.trans right.symm,?_⟩
  intro k mark
  have holds : marked (matrix a b c d) k := by
    intro s
    rw [←eqIn _ _ (pin_inside k s)]
    exact mark s
  obtain ⟨rk,aa,bb,cc,dd⟩ := each k holds
  refine ⟨ports.trans (right.symm.trans rk),?_⟩
  intro i j hi
  simpa only [aa,bb,cc,dd,sample] using eqIn i j hi

end PathExtension.PlanarCube
#print axioms PathExtension.PlanarCube.recover
#print axioms PathExtension.PlanarCube.construct
