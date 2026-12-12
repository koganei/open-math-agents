import Schedules
namespace OrderedSwaps.Network

abbrev Quad := Bool × Bool
def correctionEdges (take : Bool) : List (Quad × Quad) :=
  let a : Quad := (false,false)
  let b : Quad := (false,true)
  let c : Quad := (true,false)
  let d : Quad := (true,true)
  let e := (a,c)
  let f := (a,b)
  let g := (a,d)
  if take then [e,f,g,e,f,g] else [e,e,f,f,g,g]

theorem correction_perm (take : Bool) : (correctionEdges take).Perm (correctionEdges false) := by
  cases take <;> decide

theorem correction_action (take : Bool) (v : Quad) :
    run id (correctionEdges take) v = (v.1,v.2 ^^ take) := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> cases take <;> decide

variable {V W : Type} [DecidableEq V] [DecidableEq W]
def mapEdge (e : V ↪ W) (p : V × V) : W × W := (e p.1,e p.2)

theorem embed_swap (e : V ↪ W) (a b v : V) : Equiv.swap (e a) (e b) (e v) = e (Equiv.swap a b v) := by
  by_cases ha:v=a
  · subst v; simp
  by_cases hb:v=b
  · subst v; simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (e.injective h)) (fun h => hb (e.injective h)),
    Equiv.swap_apply_of_ne_of_ne ha hb]

theorem run_comp (s t : V → V) (xs : List (V × V)) : run (s ∘ t) xs = s ∘ run t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (step t a)

theorem run_embed (e : V ↪ W) (s : W → W) (xs : List (V × V)) (v : V) :
    run s (xs.map (mapEdge e)) (e v) = s (e (run id xs v)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,run_cons,ih,mapEdge,step,Function.comp_apply,embed_swap,Function.id_comp]
    have h := run_comp (Equiv.swap a b : V → V) id xs
    simpa only [Function.comp_id,Function.comp_apply] using
      congrArg (fun h : V → V => s (e (h v))) h.symm

omit [DecidableEq V] in
theorem run_outside (e : V ↪ W) (s : W → W) (xs : List (V × V)) (v : W)
    (out : ∀ i, v≠e i) : run s (xs.map (mapEdge e)) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨out p.1,out p.2⟩

end OrderedSwaps.Network
