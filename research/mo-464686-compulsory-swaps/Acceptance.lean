import Certificate
namespace OrderedSwaps.Verify
open OMA.S_mo_464686 OrderedSwaps.Cost

@[simp] theorem goal_len (x : Data) : (goal x).length=size x := by simp [goal,stream]
theorem goal_at (x : Data) (i : ℕ) (hi : i<size x) : (goal x)[i]?.getD 0=want x i := by
  simp [goal,stream,hi]
theorem result (x : Data) (legal : ∀ p∈order x,allowed (size x) p) :
    let final := (order x).reverse.foldl applySwap (List.range (size x))
    final.Perm (List.range (size x)) ∧ (achieves x=true ↔ final=goal x) := by
  let final := (order x).reverse.foldl applySwap (List.range (size x))
  have ex := execution (List.range (size x)) (order x).reverse (fun p hp => by simpa using legal p (by simpa using hp))
  refine ⟨ex.1,?_⟩
  have len : final.length=size x := by simpa only [List.length_range,final] using ex.1.length_eq
  have atj (j : ℕ) (hj : j<size x) : final[j]?.getD 0=iterate (guessed x) j (count x) := by
    have v := ex.2 j (by simpa using hj)
    have h := trace_lt (order x) (size x) j legal hj
    rw [iterate_eq]
    rw [List.reverse_reverse] at v
    have idx : trace (order x) j < (List.range (size x)).length := by simpa only [List.length_range] using h
    rw [List.getElem?_eq_getElem idx] at v
    simpa only [List.getElem_range,Option.getD_some,order,stream,final] using v
  simp only [achieves,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro ok
    apply List.ext_getElem (len.trans (goal_len x).symm)
    intro i hi hg
    have h : i<size x := by simpa only [goal_len] using hg
    have check := (atj i h).trans ((ok i h).trans (goal_at x i h).symm)
    simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hg,Option.getD_some] using check
  · intro eq j hj
    rw [←atj j hj,←goal_at x j hj]
    exact congrArg (fun v : List ℕ => v[j]?.getD 0) eq

theorem sound (x : Data) (pass : accepts x=true) : swapLanguage x.1 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,safe_iff] at pass
  obtain ⟨⟨⟨⟨raw,legal⟩,ordered⟩,equal⟩,hit⟩ := pass
  have perm := (counts_iff x legal ordered).mp equal
  obtain ⟨permFinal,done_⟩ := result x ordered
  have targetEq := done_.mp hit
  refine ⟨goal x,original x,raw.symm,⟨?_,?_⟩,⟨(order x).reverse,?_,?_⟩⟩
  · rw [goal_len,←targetEq]
    exact permFinal
  · intro p hp; simpa only [goal_len,allowed] using legal p hp
  · exact (List.reverse_perm _).trans perm.symm
  · rwa [goal_len]

theorem complete (w : Word) (valid : swapLanguage w) : ∃ c : Word,c.length≤w.length ∧ accepts (w,c)=true := by
  obtain ⟨t,ps,rfl,ok,chron,perm,done_⟩ := valid
  let qs := chron.reverse
  let c := certificate qs
  let x : Data := (encodeInstance t ps,c)
  have qsperm : qs.Perm ps := (List.reverse_perm _).trans perm
  have legal : ∀ p∈qs,allowed t.length p := fun p hp => ok.2 p (qsperm.mem_iff.mp hp)
  have parts := on_input t ps ok c
  have ordered : order x=qs := guess_input t ps qs legal qsperm.length_eq
  have len : size x=t.length := wires_eq _ _
  have good₁ : ∀ p∈original x,allowed (size x) p := by rw [show original x=ps from parts.2,len]; exact ok.2
  have good₂ : ∀ p∈order x,allowed (size x) p := by rw [ordered,len]; exact legal
  refine ⟨c,certificate_bound t ps qs qsperm,?_⟩
  change accepts x=true
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,safe_iff]
  refine ⟨⟨⟨⟨?_,good₁⟩,good₂⟩,(counts_iff x good₁ good₂).mpr ?_⟩,(result x good₂).2.mpr ?_⟩
  · rw [show goal x=t from parts.1,show original x=ps from parts.2]
  · rw [show original x=ps from parts.2,ordered]
    exact qsperm.symm
  · rw [ordered,show goal x=t from parts.1,len]
    simpa [qs] using done_

end OrderedSwaps.Verify

