import CanonicalData
namespace PathExtension.CanonicalNAE

structure Reader where
  done : List Lit
  pending : Option Lit

def initial : Reader := ⟨[],none⟩

def read (p : Reader) (b : Bool) : Reader :=
  match p.pending with
  | none => ⟨p.done,some (0,b)⟩
  | some (n,s) => if b then ⟨p.done,some (n+1,s)⟩ else ⟨p.done++[(n,s)],none⟩

def render (p : Reader) : List Bool := p.done.flatMap litBits ++
  p.pending.elim [] (fun l => l.2 :: List.replicate l.1 true)

theorem render_read (p : Reader) (b : Bool) : render (read p b)=render p++[b] := by
  obtain ⟨ds, _ | ⟨n,s⟩⟩ := p
  · simp [render,read]
  · cases b <;> simp [render,read,litBits,List.append_assoc,List.replicate_succ']

theorem render_fold (xs : List Bool) (p : Reader) : render (xs.foldl read p)=render p++xs := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih => simp [List.foldl_cons,ih,render_read,List.append_assoc]

theorem read_ticks (ds : List Lit) (s : Bool) (i n : ℕ) :
    (List.replicate n true).foldl read ⟨ds,some (i,s)⟩=⟨ds,some (i+n,s)⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    change (List.replicate n true).foldl read ⟨ds,some (i+1,s)⟩=_
    rw [ih,Nat.add_right_comm]
    rfl

theorem read_lit (ds : List Lit) (l : Lit) :
    (litBits l).foldl read ⟨ds,none⟩=⟨ds++[l],none⟩ := by
  rcases l with ⟨n,s⟩
  simp [litBits,List.foldl_append,read_ticks,read]

theorem read_all (ls ds : List Lit) :
    (ls.flatMap litBits).foldl read ⟨ds,none⟩=⟨ds++ls,none⟩ := by
  induction ls generalizing ds with
  | nil => simp
  | cons l ls ih => simp [List.foldl_append,read_lit,ih,List.append_assoc]

def group : List Lit → Option (List Triple)
  | [] => some []
  | a::b::c::xs => (group xs).map ((a,b,c)::·)
  | _ => none

theorem group_lits (ts : List Triple) : group (ts.flatMap lits)=some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [lits,group,ih]

theorem ungroup : ∀ (ls : List Lit) (ts : List Triple), group ls=some ts → ts.flatMap lits=ls
  | [],ts,h => by simpa [group] using congrArg (fun x => x.elim [] (List.flatMap lits)) h.symm
  | [_],_,h => by cases h
  | [_,_],_,h => by cases h
  | a::b::c::xs,ts,h => by
    change (group xs).map _=some ts at h
    obtain ⟨rest,hrest,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [lits,ungroup xs rest hrest]

theorem group_complete : ∀ (ls : List Lit), ls.length%3=0 → ∃ ts, group ls=some ts
  | [],_ => ⟨[],rfl⟩
  | [_],h => by cases h
  | [_,_],h => by cases h
  | a::b::c::xs,h => by
    simp only [List.length_cons] at h
    obtain ⟨ts,e⟩ := group_complete xs (by omega)
    exact ⟨(a,b,c)::ts,by simp [group,e]⟩

def parse (w : List Bool) : Option (List Triple) :=
  let p := w.foldl read initial
  if p.pending.isNone then group p.done else none

theorem encode_flat (ts : List Triple) : encode ts=(ts.flatMap lits).flatMap litBits := by
  rw [List.flatMap_assoc]
  rfl

theorem parse_encode (ts : List Triple) : parse (encode ts)=some ts := by
  simp [parse,encode_flat,initial,read_all,group_lits]

theorem encode_of_parse (w : List Bool) (ts : List Triple) (h : parse w=some ts) : encode ts=w := by
  have eq := render_fold w initial
  cases hp : w.foldl read initial with
  | mk ds current =>
    cases current with
    | none =>
      have hg : group ds=some ts := by simpa [parse,hp] using h
      rw [hp] at eq
      simpa [encode_flat,ungroup ds ts hg,render,initial] using eq
    | some k => simp [parse,hp] at h

def stateOf (p : Reader) : State := (p.pending.isNone,⟨p.done.length%3,Nat.mod_lt _ (by decide)⟩)

theorem state_read (p : Reader) (b : Bool) : stateOf (read p b)=next (stateOf p) b := by
  obtain ⟨ds, _ | ⟨n,s⟩⟩ := p
  · rfl
  · cases b
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [read,stateOf,next,advance,Fin.val_add]
    · rfl

theorem state_fold (w : List Bool) (p : Reader) :
    stateOf (w.foldl read p)=w.foldl next (stateOf p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => simp [List.foldl_cons,ih,state_read]

def valid (w : List Bool) : Bool := decide (w.foldl next start=start)

theorem valid_iff (w : List Bool) : valid w=true ↔ ∃ ts, parse w=some ts := by
  have st := state_fold w initial
  change stateOf (w.foldl read initial)=w.foldl next start at st
  unfold valid
  rw [decide_eq_true_eq,←st]
  cases hp : w.foldl read initial with
  | mk ds pending =>
    cases pending with
    | some k => simp [stateOf,start,parse,hp]
    | none =>
      change (true,(⟨ds.length%3,_⟩ : Fin 3))=start ↔ _
      constructor
      · intro h
        have e := congrArg (fun x : State => x.2.val) h
        obtain ⟨ts,ht⟩ := group_complete ds e
        exact ⟨ts,by simp [parse,hp,ht]⟩
      · rintro ⟨ts,ht⟩
        have hg : group ds=some ts := by simpa [parse,hp] using ht
        rw [←ungroup ds ts hg]
        refine Prod.ext ?_ ?_
        · rfl
        apply Fin.ext
        change (ts.flatMap lits).length%3=0
        have len : (ts.flatMap lits).length=3*ts.length := by
          induction ts with
          | nil => rfl
          | cons t ts ih => simp [lits] at ih ⊢; omega
        omega

end PathExtension.CanonicalNAE
