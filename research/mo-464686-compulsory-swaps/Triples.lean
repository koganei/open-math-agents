import TableBits
import ColorRoutes
namespace OrderedSwaps.Table
open OrderedSwaps.Ports

def support {n : ℕ} (r : Fin n → Cell) := Finset.univ.filter fun j => (r j).isSome
def fits {n : ℕ} (r : Fin n → Cell) (f : Fin n → Fin 3) :=
  (∀ i j,(r i).isSome → (r j).isSome → f i=f j → i=j) ∧ ∀ i k,r i=some (some k) → f i=k
def cubic {n : ℕ} (T : Grid n) := (∀ a,(support (T a)).card=3) ∧ ∀ b,(support (fun a => T a b)).card=3
def possible {n : ℕ} (T : Grid n) :=
  ∃ f : Fin n → Fin n → Fin 3, (∀ a,fits (T a) (f a)) ∧ ∀ b,fits (fun a => T a b) (fun a => f a b)

def good {n : ℕ} (honor : Bool) (r : Fin n → Cell) (g : Fin 3 → Fin n) :=
  Function.Injective g ∧ (∀ k,(r (g k)).isSome=true) ∧
    (honor=true → ∀ k b,r (g k)=some (some b) → b=k)

theorem any_triple {n : ℕ} (r : Fin n → Cell) (deg : (support r).card=3) :
    ∃ g,good false r g := by
  classical
  let e : Fin 3 ≃ ↥(support r) := Fintype.equivOfCardEq (by simp [deg])
  refine ⟨fun k => (e k).val,fun a b h => e.injective (Subtype.ext h),fun k => ?_,by simp⟩
  simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using (e k).property

theorem pinned_triple {n : ℕ} (r : Fin n → Cell) (deg : (support r).card=3) (f : Fin n → Fin 3)
    (legal : fits r f) : ∃ g,good true r g := by
  obtain ⟨g,inj,live,_⟩ := any_triple r deg
  have hi : Function.Injective (fun k => f (g k)) := fun a b h => inj (legal.1 _ _ (live a) (live b) h)
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨fun k => g (p.symm k),inj.comp p.symm.injective,fun k => live _,?_⟩
  intro _ k b hb
  exact (legal.2 _ _ hb).symm.trans (p.apply_symm_apply k)

theorem covers {n : ℕ} {r : Fin n → Cell} (deg : (support r).card=3)
    {honor g} (ok : good honor r g) (v : Fin n) (hv : (r v).isSome=true) : ∃ k,g k=v := by
  let slot (k : Fin 3) : support r := ⟨g k,by simpa [support] using ok.2.1 k⟩
  have bi : Function.Bijective slot := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => ok.1 (congrArg Subtype.val h),by simp [deg]⟩
  obtain ⟨k,eq⟩ := bi.2 ⟨v,by simpa [support] using hv⟩
  exact ⟨k,congrArg Subtype.val eq⟩

def colorOf {n} (g : Fin 3 → Fin n) (x : Fin n) : Fin 3 :=
  if x=g 0 then 0 else if x=g 1 then 1 else 2

theorem index_slot {n} (g : Fin 3 → Fin n) (inj : Function.Injective g) (k : Fin 3) : colorOf g (g k)=k := by
  fin_cases k <;> simp [colorOf,inj.eq_iff]

theorem slot_index {n} {r : Fin n → Cell} (deg : (support r).card=3) {honor g} (ok : good honor r g)
    (x : Fin n) (hx : (r x).isSome=true) : g (colorOf g x)=x := by
  obtain ⟨k,rfl⟩ := covers deg ok x hx
  rw [index_slot g ok.1]

theorem inactive_color {n} {r : Fin n → Cell} {honor g} (ok : good honor r g) (x : Fin n)
    (hx : (r x).isSome=false) : colorOf g x=2 := by
  have ne (k : Fin 3) : x≠g k := by intro e; rw [e,ok.2.1] at hx; contradiction
  simp [colorOf,ne]

def triple {n : ℕ} (q : Fin (n*(n*n))) (c : Fin 3) : Fin n :=
  let f : Fin n × Fin (n*n) := finProdFinEquiv.symm q
  let s : Fin n × Fin n := finProdFinEquiv.symm f.2
  ![f.1,s.1,s.2] c
def pack {n : ℕ} (g : Fin 3 → Fin n) : Fin (n*(n*n)) :=
  finProdFinEquiv (g 0,finProdFinEquiv (g 1,g 2))
theorem triple_pack {n : ℕ} (g : Fin 3 → Fin n) : triple (pack g)=g := by
  funext k; fin_cases k <;> simp [pack,triple]

def coord (n j c : ℕ) := if c=0 then j/(n*n) else if c=1 then (j%(n*n))/n else (j%(n*n))%n
theorem coord_eq {n} (j : Fin (n*(n*n))) (k : Fin 3) : coord n j.val k.val=(triple j k).val := by
  fin_cases k <;> rfl

end OrderedSwaps.Table

