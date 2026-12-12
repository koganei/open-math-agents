import TraceMath
namespace OrderedSwaps.Verify
open OMA.S_mo_464686 OrderedSwaps.Cost OrderedSwaps.Frames

abbrev Data := Word × Word
def size (x : Data) := wires x.1
def count (x : Data) := stages x.1
def want (x : Data) := label x.1
def given (x : Data) (i : ℕ) : Pair := (endpoint x.1 i 0,endpoint x.1 i 1)
def guessEnd (x : Data) (i side : ℕ) := bounded (size x) (field x.2 (2*i+side))
def guessed (x : Data) (i : ℕ) : Pair := (guessEnd x i 0,guessEnd x i 1)
def stream {α : Type} (m : ℕ) (f : ℕ → α) := (List.range m).map f
def goal (x : Data) := stream (size x) (want x)
def original (x : Data) := stream (count x) (given x)
def order (x : Data) := stream (count x) (guessed x)

def safe (n m : ℕ) (f : ℕ → Pair) := (List.range m).all (fun i => decide ((f i).1<n) && decide ((f i).2<n))
def freq (m : ℕ) (f : ℕ → Pair) (a b : ℕ) :=
  ((List.range m).filter (fun i => decide ((f i).1=a) && decide ((f i).2=b))).length
def counts (x : Data) := (List.range (size x)).all fun a => (List.range (size x)).all fun b =>
  decide (freq (count x) (given x) a b=freq (count x) (guessed x) a b)
def achieves (x : Data) := (List.range (size x)).all fun j => decide (iterate (guessed x) j (count x)=want x j)
def accepts (x : Data) := decide (encodeInstance (goal x) (original x)=x.1) &&
  safe (size x) (count x) (given x) && safe (size x) (count x) (guessed x) && counts x && achieves x

theorem safe_iff (n m : ℕ) (f : ℕ → Pair) : safe n m f=true ↔ ∀ p∈stream m f,allowed n p := by
  simp [safe,stream,allowed]

theorem freq_count (m : ℕ) (f : ℕ → Pair) (a b : ℕ) : freq m f a b=(stream m f).count (a,b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [freq,stream,List.range_succ,List.map_append,List.count_append,List.map_cons,List.map_nil,
      List.filter_append,List.length_append] at ih ⊢
    rw [ih]
    obtain hvdef : ∃ u v, f m=(u,v) := ⟨_,_,rfl⟩
    obtain ⟨u,v,eq⟩ := hvdef
    by_cases hu:u=a <;> by_cases hv:v=b <;> simp_all

theorem counts_iff (x : Data) (safe₁ : ∀ p∈original x,allowed (size x) p)
    (safe₂ : ∀ p∈order x,allowed (size x) p) : counts x=true ↔ (original x).Perm (order x) := by
  simp only [counts,List.all_eq_true,List.mem_range,decide_eq_true_eq,freq_count,List.perm_iff_count]
  constructor
  · intro h p
    obtain ⟨a,b⟩ := p
    by_cases legal : allowed (size x) (a,b)
    · exact h a legal.1 b legal.2
    have no₁ : (a,b)∉original x := fun mem => legal (safe₁ _ mem)
    have no₂ : (a,b)∉order x := fun mem => legal (safe₂ _ mem)
    exact (List.count_eq_zero.mpr no₁).trans (List.count_eq_zero.mpr no₂).symm
  · intro h a _ b _; exact h (a,b)

theorem normalized {α : Type} (ls : List α) (d : α) :
    stream ls.length (fun i => ls[i]?.getD d)=ls := by
  apply List.ext_getElem
  · simp [stream]
  · intro j _ hj; simp [stream,hj]

theorem on_input (t : List ℕ) (ps : List Pair) (valid : WellFormed t ps) (v : Word) :
    goal (encodeInstance t ps,v)=t ∧ original (encodeInstance t ps,v)=ps := by
  unfold goal original size count want given
  change stream (wires (encodeInstance t ps)) (label (encodeInstance t ps))=t ∧ _
  rw [wires_eq,show label (encodeInstance t ps)=(fun i => t[i]?.getD 0) from funext (labels_eq t ps valid)]
  refine ⟨normalized _ _,?_⟩
  change stream (stages (encodeInstance t ps)) (fun i => (endpoint (encodeInstance t ps) i 0,endpoint (encodeInstance t ps) i 1))=ps
  rw [stages_eq,show (fun i => (endpoint (encodeInstance t ps) i 0,endpoint (encodeInstance t ps) i 1))=(fun i => ps[i]?.getD (0,0)) from funext (endpoints_eq t ps valid)]
  exact normalized _ _

def certificate (ps : List Pair) := encoded (ends ps)
theorem guess_input (t : List ℕ) (ps qs : List Pair) (legal : ∀ p∈qs,allowed t.length p)
    (length : qs.length=ps.length) :
    order (encodeInstance t ps,certificate qs)=qs := by
  have bounds : ∀ k∈ends qs,k<t.length := by
    intro k hk
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (legal p hp).1
    · exact (legal p hp).2
  unfold order count guessed guessEnd size certificate
  simp only [wires_eq,stages_eq,Nat.add_zero,load_value _ (ends qs) bounds,ends_get]
  rw [←length]
  exact normalized _ _

theorem certificate_bound (t : List ℕ) (ps qs : List Pair) (perm : qs.Perm ps) :
    (certificate qs).length≤(encodeInstance t ps).length := by
  have eq : (certificate qs).length=(certificate ps).length := by
    apply List.Perm.length_eq
    have he : (ends qs).Perm (ends ps) := perm.flatMap (fun _ _ => List.Perm.refl _)
    exact (he.map Computability.encodeNat).flatMap (fun _ _ => List.Perm.refl _)
  rw [eq,word_eq,List.length_append]
  exact Nat.le_add_left _ _

end OrderedSwaps.Verify

