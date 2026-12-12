import OMAReductions.R_mo_267038_R2
import Mathlib

/-! Each path part chooses a distinct ordered edge of the input. This bounds the full path
transcript and gives the complete NP witness argument independently of the verifier implementation. -/
namespace PathTranscript
open OMA.S_mo_267038
noncomputable section

def matrix {n} (G : SimpleGraph (Fin n)) : List Bool := by
  classical exact (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)
def bitLabel {n} (v : Fin n) := (List.finRange n).map fun w => decide (w=v)
def bitPath {n} (a : Fin 4 → Fin n) := (List.finRange 4).flatMap fun i => bitLabel (a i)

theorem dissect {n} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) :
    encode G paths=List.replicate n true++false::(matrix G++paths.flatMap bitPath) := by
  classical
  simp only [encode,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem prefix_free (n m : ℕ) (a b : List Bool)
    (eq : List.replicate n true++false::a=List.replicate m true++false::b) : n=m ∧ a=b := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at eq
    | succ m =>
      obtain ⟨rfl,rfl⟩ := ih m (by simpa [List.replicate_succ] using eq)
      exact ⟨rfl,rfl⟩

theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : ℕ) (size : ∀ x,(f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,size,Nat.succ_mul,Nat.add_comm]

theorem flat_compare {α β : Type} (xs : List α) (f g : α → List β) (size : ∀ x,(f x).length=(g x).length)
    (eq : xs.flatMap f=xs.flatMap g) : ∀ x∈xs,f x=g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.append_inj eq (size a)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact first
    · exact ih tail x hx

theorem matrix_length {n} (G : SimpleGraph (Fin n)) : (matrix G).length=n*n := by
  classical unfold matrix
  rw [flat_length _ _ n (by simp),List.length_finRange]

theorem matrix_inj {n} : Function.Injective (matrix (n := n)) := by
  classical
  intro G H eq
  ext i j
  have rows := flat_compare (List.finRange n) _ _ (by simp) eq i (by simp)
  have same := (List.map_inj_left.mp rows) j (by simp)
  change decide (G.Adj i j)=decide (H.Adj i j) at same
  simpa using same

theorem label_inj {n} : Function.Injective (bitLabel (n := n)) := by
  intro x y eq
  have h := (List.map_inj_left.mp eq) x (by simp)
  simpa using h

theorem path_size {n} (a : Fin 4 → Fin n) : (bitPath a).length=4*n := by
  unfold bitPath
  rw [flat_length _ _ n (by simp [bitLabel]),List.length_finRange]

theorem bitpath_inj {n} : Function.Injective (bitPath (n := n)) := by
  intro a b eq
  funext i
  exact label_inj (flat_compare (List.finRange 4) _ _ (by simp [bitLabel]) eq i (by simp))

theorem flat_inj {α β : Type} (f : α → List β) (hf : Function.Injective f) (k : ℕ)
    (pos : 0<k) (sz : ∀ a,(f a).length=k) : Function.Injective (fun xs : List α => xs.flatMap f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    have lens := congrArg List.length eq
    simp only [List.flatMap_nil,List.length_nil,flat_length ys f k sz] at lens
    have yl : ys.length=0 := by rcases Nat.mul_eq_zero.mp lens.symm with h|h <;> omega
    simpa using (List.length_eq_zero_iff.mp yl).symm
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) eq
    · have lens := congrArg List.length eq
      simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,sz] at lens
      omega
    · obtain ⟨first,tail⟩ := List.append_inj eq ((sz x).trans (sz y).symm)
      rw [hf first,ih tail]

theorem same_code {n} (G H : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n))
    (eq : encode G xs=encode H ys) : G=H ∧ xs=ys := by
  rw [dissect,dissect] at eq
  have payload := (prefix_free n n _ _ eq).2
  obtain ⟨gm,pm⟩ := List.append_inj payload ((matrix_length G).trans (matrix_length H).symm)
  refine ⟨matrix_inj gm,?_⟩
  cases n with
  | zero =>
    have empty (zs : List (Fin 4 → Fin 0)) : zs=[] := by
      cases zs with
      | nil => rfl
      | cons z _ => exact Fin.elim0 (z 0)
    rw [empty xs,empty ys]
  | succ n => exact flat_inj _ bitpath_inj (4*(n+1)) (by omega) path_size pm

theorem recognition_encode {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    Recognition (encode G xs) ↔
      (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧ Extends G xs := by
  constructor
  · rintro ⟨m,H,ys,eq,rest⟩
    have pref := eq
    rw [dissect,dissect] at pref
    obtain ⟨rfl,_⟩ := prefix_free m n _ _ pref
    obtain ⟨rfl,rfl⟩ := same_code H G ys xs eq
    exact rest
  · exact fun h => ⟨n,G,xs,rfl,h⟩
theorem code_length {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    (encode G xs).length=n+1+n*n+xs.length*(4*n) := by
  rw [dissect,List.length_append,List.length_cons,List.length_replicate,List.length_append,matrix_length,flat_length _ _ _ path_size]
  omega


end
end PathTranscript


namespace PathTranscript
open Finset OMA.S_mo_267038
noncomputable section

def transcript {n} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :=
  (∀ a∈xs,IsPath G a ∧ pathEdges a∈ys.toFinset.image pathEdges) ∧
  (∀ b∈ys,IsPath G b) ∧
  (∀ e∈G.edgeSet,∃! P,P∈ys.toFinset.image pathEdges ∧ e∈P)

theorem transcript_sound {n} {G : SimpleGraph (Fin n)} {xs ys : List (Fin 4 → Fin n)}
    (h : transcript G xs ys) : Extends G xs := by
  refine ⟨ys.toFinset.image pathEdges,h.1,?_,h.2.2⟩
  intro P mem
  obtain ⟨a,hm,rfl⟩ := mem_image.mp mem
  exact ⟨a,h.2.1 _ (List.mem_toFinset.mp hm),rfl⟩

theorem chosen_transcript {n} {G : SimpleGraph (Fin n)} {xs : List (Fin 4 → Fin n)}
    (parts : Finset (Finset (Sym2 (Fin n)))) (req : ∀ a∈xs,IsPath G a ∧ pathEdges a∈parts)
    (path : ∀ P∈parts,∃ a,IsPath G a ∧ P=pathEdges a)
    (cover : ∀ e∈G.edgeSet,∃! P,P∈parts ∧ e∈P) :
    ∃ ys,ys.length=parts.card ∧ transcript G xs ys := by
  classical
  let rep (P : parts) := (path P.val P.prop).choose
  have spec (P : parts) : IsPath G (rep P) ∧ P.val=pathEdges (rep P) := (path P.val P.prop).choose_spec
  let ys := (univ : Finset parts).toList.map rep
  have images : ys.toFinset.image pathEdges=parts := by
    ext P
    constructor
    · intro hm
      obtain ⟨a,am,rfl⟩ := mem_image.mp hm
      obtain ⟨T,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp am)
      exact (spec T).2 ▸ T.prop
    · intro Pm
      let t : parts := ⟨P,Pm⟩
      exact mem_image.mpr ⟨rep t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,by simp,rfl⟩),(spec t).2.symm⟩
  refine ⟨ys,by simp [ys],?_⟩
  unfold transcript
  rw [images]
  refine ⟨req,?_,cover⟩
  intro a hm
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hm
  exact (spec T).1

theorem transcript_exists {n} {G : SimpleGraph (Fin n)} {xs : List (Fin 4 → Fin n)}
    (h : Extends G xs) : ∃ ys,ys.length≤n*n ∧ transcript G xs ys := by
  classical
  obtain ⟨parts,req,path,cover⟩ := h
  obtain ⟨ys,len,cert⟩ := chosen_transcript parts req path cover
  let rep (P : parts) := (path P.val P.prop).choose
  have spec (P : parts) : IsPath G (rep P) ∧ P.val=pathEdges (rep P) := (path P.val P.prop).choose_spec
  let key (P : parts) := (rep P 0,rep P 1)
  have keyed : Function.Injective key := by
    intro P Q eq
    have eP : s(rep P 0,rep P 1)∈G.edgeSet := (spec P).1.2.1
    have contain (T : parts) : s(rep T 0,rep T 1)∈T.val := by rw [(spec T).2]; simp [pathEdges]
    have wires : s(rep P 0,rep P 1)=s(rep Q 0,rep Q 1) := congrArg (fun x : Fin n×Fin n => s(x.1,x.2)) eq
    exact Subtype.ext ((cover _ eP).unique ⟨P.prop,contain P⟩ ⟨Q.prop,wires ▸ contain Q⟩)
  have bound := Fintype.card_le_of_injective _ keyed
  exact ⟨ys,len.trans_le (by simpa using bound),cert⟩

def witness (x w : List Bool) := ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)),
  encode G xs=x ∧ encode G ys=w ∧ (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧ transcript G xs ys

theorem short_witness (x : List Bool) :
    Recognition x ↔ ∃ w, w.length≤(x.length+1)*(4*x.length+1) ∧ witness x w := by
  constructor
  · rintro ⟨n,G,xs,rfl,deg,bridge,h⟩
    obtain ⟨ys,len,cert⟩ := transcript_exists h
    refine ⟨encode G ys,?_,n,G,xs,ys,rfl,rfl,deg,bridge,cert⟩
    let L := (encode G xs).length
    have eq : L=n+1+n*n+xs.length*(4*n) := code_length G xs
    have a : n≤L := by omega
    have b : ys.length≤L := by omega
    have prod := Nat.mul_le_mul b (Nat.mul_le_mul_left 4 a)
    rw [code_length G ys]
    change _≤(L+1)*(4*L+1)
    nlinarith only [prod,(show n+1+n*n≤L by omega)]
  · rintro ⟨w,_,n,G,xs,ys,rfl,_,deg,bridge,cert⟩
    exact ⟨n,G,xs,rfl,deg,bridge,transcript_sound cert⟩
end
end PathTranscript


namespace PathTranscript
open OMA.S_mo_267038

def readHeader : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false::tail => some (0,tail)
  | true::tail => (readHeader tail).map fun (n,rest) => (n+1,rest)

theorem read_header (n : ℕ) (tail : List Bool) :
    readHeader (List.replicate n true++false::tail)=some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,readHeader,ih]

def blocks {α : Type} (width : ℕ) : ℕ → List α → List (List α)
  | 0,_ => []
  | k+1,word => word.take width :: blocks width k (word.drop width)

theorem blocks_flat {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (size : ∀ a,(f a).length=k)
    (tail : List β) : blocks k l.length (l.flatMap f++tail)=l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.length_cons,List.flatMap_cons,List.append_assoc,blocks,
      List.take_left' (size a),List.drop_left' (size a),ih,List.map_cons]

def findLabel (n : ℕ) (word : List Bool) : Option (Fin n) :=
  (List.finRange n).find? fun i => ((List.finRange n).map fun j => decide (j=i)) == word

theorem find_label {n} (v : Fin n) : findLabel n (bitLabel v)=some v := by
  let test (i : Fin n) := bitLabel i == bitLabel v
  change (List.finRange n).find? test=some v
  have ok : ((List.finRange n).find? test).isSome :=
    List.find?_isSome.mpr ⟨v,by simp,by simp [test]⟩
  cases h : (List.finRange n).find? test with
  | none => simp [h] at ok
  | some w =>
    have found : test w := List.find?_some h
    have hv : w=v := label_inj (beq_iff_eq.mp found)
    rw [hv]

def parsePath (n : ℕ) (word : List Bool) : Option (Fin 4 → Fin n) := do
  let [x,y,z,t] ← (blocks n 4 word).mapM (findLabel n) | none
  return ![x,y,z,t]

theorem parse_path {n} (p : Fin 4 → Fin n) : parsePath n (bitPath p)=some p := by
  have split : blocks n 4 (bitPath p)=(List.finRange 4).map (fun i => bitLabel (p i)) := by
    simpa [bitPath] using blocks_flat (List.finRange 4) (fun i => bitLabel (p i)) n (by simp [bitLabel]) []
  have four : List.finRange 4=[0,1,2,3] := rfl
  simp [parsePath,split,four,find_label,List.mapM_cons,List.mapM_nil]
  funext i
  fin_cases i <;> rfl

def rowBits (n : ℕ) (word : List Bool) := blocks n n word

theorem matrix_rows {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (tail : List Bool) :
    rowBits n (matrix G++tail)=(List.finRange n).map (fun u => (List.finRange n).map fun v => decide (G.Adj u v)) := by
  classical
  unfold rowBits matrix
  have dec (u v : Fin n) : @decide (G.Adj u v) (Classical.propDecidable _) = decide (G.Adj u v) := by simp
  simp_rw [dec]
  simpa using blocks_flat (List.finRange n) (fun u => (List.finRange n).map fun v => decide (G.Adj u v)) n (by simp) tail
end PathTranscript

namespace PathTranscript
open OMA.S_mo_267038

def rowsOf {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (List.finRange n).map fun u => (List.finRange n).map fun v => decide (G.Adj u v)

def cell {n} (rows : List (List Bool)) (u v : Fin n) := (rows.getD u.val []).getD v.val false

def rowGraph (n : ℕ) (rows : List (List Bool)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => cell rows u v = true)

instance {n rows} : DecidableRel (rowGraph n rows).Adj := by
  unfold rowGraph
  infer_instance

theorem get_at {α : Type} {n} (f : Fin n → α) (v : Fin n) (d : α) :
    ((List.finRange n).map f).getD v.val d=f v := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem graph_rows {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : rowGraph n (rowsOf G)=G := by
  ext u v
  simp only [rowGraph,SimpleGraph.fromRel_adj,cell,rowsOf,get_at,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact h.symm
  · exact fun h => ⟨h.ne,Or.inl h⟩

structure Packet (n : ℕ) where
  rows : List (List Bool)
  paths : List (Fin 4 → Fin n)

def emit {n} (p : Packet n) : List Bool :=
  List.replicate n true ++ false::((rowsOf (rowGraph n p.rows)).flatten ++
    p.paths.flatMap bitPath)

theorem emit_eq {n} (p : Packet n) : emit p=encode (rowGraph n p.rows) p.paths := by
  classical
  rw [dissect]
  have de (u v : Fin n) : @decide ((rowGraph n p.rows).Adj u v) (Classical.propDecidable _) = decide ((rowGraph n p.rows).Adj u v) := by simp
  simp [emit,rowsOf,matrix,List.flatMap_def,de]

def scanPaths (n : ℕ) (tail : List Bool) : Option (List (Fin 4 → Fin n)) :=
  (blocks (4*n) (tail.length/(4*n)) tail).mapM (parsePath n)

theorem scan_paths {n} (xs : List (Fin 4 → Fin n)) : scanPaths n (xs.flatMap bitPath)=some xs := by
  cases n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a _ => exact Fin.elim0 (a 0)
  | succ n =>
    have b := blocks_flat xs bitPath (4*(n+1)) (fun a => path_size a) []
    simp only [List.append_nil] at b
    simp only [scanPaths,flat_length xs bitPath _ path_size,Nat.mul_div_cancel _ (by omega : 0<4*(n+1)),b]
    clear b
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.mapM_cons,parse_path,ih]; rfl

def readBody (n : ℕ) (word : List Bool) : Option (Packet n) := do
  let xs ← scanPaths n (word.drop (n*n))
  return ⟨rowBits n word,xs⟩

theorem read_body {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs : List (Fin 4 → Fin n)) :
    readBody n (matrix G++xs.flatMap bitPath)=some ⟨rowsOf G,xs⟩ := by
  simp [readBody,List.drop_left' (matrix_length G),scan_paths,matrix_rows,rowsOf]

/-- Read the payload, then check the canonical encoding to reject malformed words. -/
def readPacket (n : ℕ) (word : List Bool) : Option (Packet n) := do
  let p ← readBody n (word.drop (n+1))
  if emit p == word then return p else none

theorem packet_sound {n word} {p : Packet n} (h : readPacket n word=some p) :
    encode (rowGraph n p.rows) p.paths=word := by
  unfold readPacket at h
  cases eq : readBody n (word.drop (n+1)) with
  | none => simp [eq] at h
  | some q =>
    rw [eq] at h
    change (if emit q == word then some q else none)=some p at h
    split at h
    · next ok => cases h; simpa [←emit_eq] using ok
    · contradiction

theorem packet_complete {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs : List (Fin 4 → Fin n)) :
    readPacket n (encode G xs)=some ⟨rowsOf G,xs⟩ := by
  have head : ∀ t : List Bool,(List.replicate n true++false::t).drop (n+1)=t := by
    intro t
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  have drop : (encode G xs).drop (n+1)=matrix G++xs.flatMap bitPath := by rw [dissect,head]
  unfold readPacket
  rw [drop,read_body]
  change (if emit (⟨rowsOf G,xs⟩ : Packet n) == encode G xs then _ else _) = _
  simp [emit_eq,graph_rows]
end PathTranscript

namespace PathTranscript
open Finset SimpleGraph

/-- A backward breadth-first search. Each iteration filters the vertices against the preceding finite set. -/
def ball {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) : ℕ → Finset (Fin n)
  | 0 => {t}
  | k+1 =>
    let old := ball G t k
    univ.filter fun v => v∈old ∨ ∃ u : Fin n,u∈old ∧ G.Adj v u

theorem ball_exact {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) (k : ℕ) :
    ∀ v, v∈ball G t k ↔ ∃ p : G.Walk v t,p.length≤k := by
  induction k with
  | zero =>
    intro v
    simp only [ball,mem_singleton]
    constructor
    · rintro rfl; exact ⟨.nil,by simp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ k ih =>
    intro v
    simp only [ball,mem_filter,mem_univ,true_and]
    constructor
    · rintro (hm|⟨u,hu,e⟩)
      · obtain ⟨p,h⟩ := (ih v).mp hm
        exact ⟨p,by omega⟩
      · obtain ⟨p,h⟩ := (ih u).mp hu
        exact ⟨.cons e p,by simpa using h⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil,by simp⟩)
      | cons e p => exact Or.inr ⟨_,(ih _).mpr ⟨p,by simpa using hp⟩,e⟩

theorem ball_reachable {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t v : Fin n) :
    v∈ball G t n ↔ G.Reachable v t := by
  rw [ball_exact]
  constructor
  · rintro ⟨p,_⟩; exact ⟨p⟩
  · intro h
    obtain ⟨p,hp⟩ := h.exists_isPath
    exact ⟨p,by have bound := hp.length_lt; simpa using bound.le⟩

abbrev deleteOne {n} (G : SimpleGraph (Fin n)) (u v : Fin n) := G.deleteEdges {s(u,v)}


def bridgeFree {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  decide (∀ u v : Fin n,G.Adj u v → u∈ball (deleteOne G u v) v n)

theorem bridge_correct {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    bridgeFree G = true ↔ ∀ e∈G.edgeSet,¬G.IsBridge e := by
  rw [bridgeFree,decide_eq_true_eq]
  constructor
  · intro h e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro edge
      rw [SimpleGraph.isBridge_iff,not_not]
      exact (ball_reachable _ _ _).mp (h u v edge)
  · intro h u v uv
    apply (ball_reachable _ _ _).mpr
    exact Classical.byContradiction (h s(u,v) uv)
end PathTranscript

namespace PathTranscript
open Finset SimpleGraph OMA.S_mo_267038

def cubicTest {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  decide (∀ v,(univ.filter (G.Adj v)).card=3)

theorem cubic_test {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cubicTest G = true ↔ ∀ v,(G.neighborSet v).ncard=3 := by
  rw [cubicTest,decide_eq_true_eq]
  have sets (v : Fin n) : G.neighborSet v=↑(univ.filter (G.Adj v)) := by ext; simp
  simp only [sets,Set.ncard_coe_finset]

def pathTest {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin 4 → Fin n) : Bool :=
  decide ((∀ i j : Fin 4,a i=a j → i=j) ∧ G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3))

theorem path_test {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin 4 → Fin n) :
    pathTest G a=true ↔ IsPath G a := by rw [pathTest,decide_eq_true_eq]; rfl

def partsTest {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs ys : List (Fin 4 → Fin n)) : Bool :=
  let parts := (ys.map pathEdges).toFinset
  xs.all (fun a => pathTest G a && decide (pathEdges a∈parts)) &&
    ys.all (pathTest G) &&
    decide (∀ i j : Fin n,G.Adj i j → (parts.filter (fun P => s(i,j)∈P)).card=1)

theorem parts_test {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs ys : List (Fin 4 → Fin n)) :
    partsTest G xs ys=true ↔ transcript G xs ys := by
  have image_eq : (ys.map pathEdges).toFinset=ys.toFinset.image pathEdges := by ext; simp
  simp only [partsTest,Bool.and_eq_true,List.all_eq_true,path_test,decide_eq_true_eq,image_eq,
    card_eq_one_iff_existsUnique,mem_filter,transcript,and_assoc]
  apply and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h e
    induction e using Sym2.inductionOn with
    | _ u v => exact h u v
  · exact fun h i j edge => h s(i,j) edge

def inspect {n} (p q : Packet n) : Bool :=
  let G := rowGraph n p.rows
  (p.rows == q.rows) && cubicTest G && bridgeFree G && partsTest G p.paths q.paths

def verifier (x w : List Bool) : Bool :=
  match readHeader x with
  | none => false
  | some (n,_) =>
    match readPacket n x,readPacket n w with
    | some p,some q => inspect p q
    | _,_ => false

theorem verifier_sound {x w} (h : verifier x w=true) : witness x w := by
  unfold verifier at h
  cases eq : readHeader x with
  | none => simp [eq] at h
  | some ab =>
    obtain ⟨n,tail⟩ := ab
    cases px : readPacket n x with
    | none => simp [eq,px] at h
    | some p =>
      cases qw : readPacket n w with
      | none => simp [eq,px,qw] at h
      | some q =>
        simp only [eq,px,qw,inspect,Bool.and_eq_true,beq_iff_eq,cubic_test,bridge_correct,parts_test] at h
        obtain ⟨⟨⟨same,deg⟩,bridge⟩,parts⟩ := h
        exact ⟨n,rowGraph n p.rows,p.paths,q.paths,packet_sound px,same ▸ packet_sound qw,deg,bridge,parts⟩

theorem verifier_complete {x w} (h : witness x w) : verifier x w=true := by
  classical
  obtain ⟨n,G,xs,ys,rfl,rfl,deg,bridge,parts⟩ := h
  have hd : readHeader (encode G xs)=some (n,matrix G++xs.flatMap bitPath) := by rw [dissect,read_header]
  simp only [verifier,hd,packet_complete,inspect,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,cubic_test,
    bridge_correct,parts_test,graph_rows]
  exact ⟨⟨deg,bridge⟩,parts⟩

theorem verifier_exact (x w : List Bool) : verifier x w=true ↔ witness x w :=
  ⟨verifier_sound,verifier_complete⟩

theorem recognition_verifier (x : List Bool) :
    Recognition x ↔ ∃ w, w.length≤(x.length+1)*(4*x.length+1) ∧ verifier x w=true := by
  simp only [verifier_exact,short_witness]
end PathTranscript

namespace PathTranscript.PairMachine
open Turing TM2 StateTransition OMA.S_mo_267038

abbrev Cmd := TM2.Stmt (fun _ : Bool => Bool) Bool Bool

def resetGo (label : Bool) : Cmd := .load (fun _ => false) (.goto (fun _ => label))

def program : Bool → Cmd
  | false => .pop false (fun _ x => x.getD false)
      (.branch id (.push true (fun _ => true) (resetGo false)) (resetGo true))
  | true => .pop true (fun _ x => x.isSome)
      (.branch id (.pop false (fun _ _ => false) (resetGo true)) (.load (fun _ => false) .halt))

abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  m := program

def cfg (label : Option Bool) (input counter : List Bool) : machine.Cfg :=
  ⟨label,false,fun k => if (k : Bool) then counter else input⟩

theorem ext_cfg {a b : machine.Cfg} (label : a.l=b.l) (state : a.var=b.var)
    (tapes : ∀ k,a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext tapes

theorem init_cfg (s : List Bool) : initList machine s=cfg (some false) s [] := by
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

theorem halt_cfg (s : List Bool) : haltList machine s=cfg none s [] := by
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

theorem count_one (bs cs : List Bool) :
    machine.step (cfg (some false) (true::bs) cs)=some (cfg (some false) bs (true::cs)) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

theorem separator (bs cs : List Bool) :
    machine.step (cfg (some false) (false::bs) cs)=some (cfg (some true) bs cs) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

theorem skip_one (b : Bool) (bs cs : List Bool) :
    machine.step (cfg (some true) (b::bs) (true::cs))=some (cfg (some true) bs cs) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

theorem finish (bs : List Bool) : machine.step (cfg (some true) bs [])=some (cfg none bs []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  intro k
  cases k <;> rfl

def oneStep {α : Type} {f : α → Option α} {a b : α} (h : f a=some b) :
    EvalsToInTime f a (some b) 1 := ⟨⟨1,h⟩,Nat.le_refl _⟩

def prepend {α : Type} {f : α → Option α} {a b z : α} {m : ℕ} (h : f a=some b)
    (run : EvalsToInTime f b (some z) m) : EvalsToInTime f a (some z) (m+1) :=
  EvalsToInTime.trans _ 1 m _ _ _ (oneStep h) run

theorem replicate_move (n : ℕ) (cs : List Bool) :
    List.replicate n true++true::cs=true::(List.replicate n true++cs) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (true :: ·) ih

def readCount (n : ℕ) (bs cs : List Bool) : EvalsToInTime machine.step
    (cfg (some false) (List.replicate n true++false::bs) cs)
    (some (cfg (some true) bs (List.replicate n true++cs))) (n+1) := by
  induction n generalizing cs with
  | zero => exact oneStep (separator bs cs)
  | succ n ih =>
    have run := prepend (count_one (List.replicate n true++false::bs) cs) (ih (true::cs))
    simpa [List.replicate_succ,replicate_move] using run

def readSkip (xs w : List Bool) : EvalsToInTime machine.step
    (cfg (some true) (xs++w) (List.replicate xs.length true)) (some (cfg none w [])) (xs.length+1) := by
  induction xs with
  | nil => exact oneStep (finish w)
  | cons b xs ih =>
    simpa [List.replicate_succ] using prepend (skip_one b (xs++w) (List.replicate xs.length true)) ih

def pairRun (x w : List Bool) : TM2OutputsInTime machine (encodePair (x,w)) (some w) (2*x.length+2) := by
  have first := readCount x.length (x++w) []
  simp only [List.append_nil] at first
  have steps := EvalsToInTime.trans machine.step _ _ _ _ _ first (readSkip x w)
  change EvalsToInTime _ (initList machine _) (some (haltList machine w)) _
  rw [init_cfg,halt_cfg]
  simp only [encodePair,List.append_assoc,List.cons_append,List.nil_append]
  simpa [Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using steps

noncomputable def sndMachine : TM2ComputableInPolyTime encodePair id Prod.snd where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+1
  outputsFun := by
    rintro ⟨x,w⟩
    have run := pairRun x w
    change TM2OutputsInTime machine ((encodePair (x,w)).map id) (some (w.map id)) _
    rw [List.map_id,List.map_id]
    exact {run with steps_le_m := run.steps_le_m.trans (by simp [encodePair]; omega)}

theorem finite_snd : PolyTime encodePair id Prod.snd :=
  ⟨sndMachine,fun _ => inferInstanceAs (Finite Bool)⟩
end PathTranscript.PairMachine

namespace PathTranscript.FirstMachine
open Turing TM2 StateTransition OMA.S_mo_267038

abbrev Cmd := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool)
def jump (i : Fin 4) : Cmd := .load (fun _ => none) (.goto (fun _ => i))
def fetch (i : Fin 3) (q : Cmd) : Cmd := .pop i (fun _ b => b) q
def branch? (a b : Cmd) : Cmd := .branch Option.isSome a b
def prog (i : Fin 4) : Cmd := ![
  fetch 0 (.branch (fun b => b.getD false) (.push 1 (fun _ => true) (jump 0)) (jump 1)),
  fetch 1 (branch? (fetch 0 (.push 2 (fun b => b.getD false) (jump 1))) (jump 2)),
  fetch 0 (branch? (jump 2) (jump 3)),
  fetch 2 (branch? (.push 0 (fun b => b.getD false) (jump 3)) (.load (fun _ => none) .halt))] i

abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

def cf (i : Option (Fin 4)) (data marks buffer : List Bool) : machine.Cfg := ⟨i,none,![data,marks,buffer]⟩

theorem ext_cfg {a b : machine.Cfg} (l : a.l=b.l) (v : a.var=b.var) (s : ∀ k,a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext s

theorem header_bit (xs c r : List Bool) :
    machine.step (cf (some 0) (true::xs) c r)=some (cf (some 0) xs (true::c) r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem header_end (xs c r : List Bool) :
    machine.step (cf (some 0) (false::xs) c r)=some (cf (some 1) xs c r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem copy_bit (b : Bool) (xs c r : List Bool) :
    machine.step (cf (some 1) (b::xs) (true::c) r)=some (cf (some 1) xs c (b::r)) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem copy_end (xs r : List Bool) :
    machine.step (cf (some 1) xs [] r)=some (cf (some 2) xs [] r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem erase_bit (b : Bool) (xs r : List Bool) :
    machine.step (cf (some 2) (b::xs) [] r)=some (cf (some 2) xs [] r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem erase_end (r : List Bool) :
    machine.step (cf (some 2) [] [] r)=some (cf (some 3) [] [] r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem restore_bit (b : Bool) (r bs : List Bool) :
    machine.step (cf (some 3) bs [] (b::r))=some (cf (some 3) (b::bs) [] r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl
theorem restore_end (bs : List Bool) :
    machine.step (cf (some 3) bs [] [])=some (cf none bs [] []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

def headRun (n : ℕ) (xs cs : List Bool) : EvalsToInTime machine.step
    (cf (some 0) (List.replicate n true++false::xs) cs [])
    (some (cf (some 1) xs (List.replicate n true++cs) [])) (n+1) := by
  induction n generalizing cs with
  | zero => exact PairMachine.oneStep (header_end _ _ _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (header_bit _ cs []) (ih (true::cs))

def copyRun (xs w buf : List Bool) : EvalsToInTime machine.step
    (cf (some 1) (xs++w) (List.replicate xs.length true) buf)
    (some (cf (some 2) w [] (xs.reverse++buf))) (xs.length+1) := by
  induction xs generalizing buf with
  | nil => exact PairMachine.oneStep (copy_end _ _)
  | cons b xs ih =>
    simpa [List.replicate_succ,List.append_assoc] using
      PairMachine.prepend (copy_bit b (xs++w) _ buf) (ih (b::buf))

def eraseRun (w buf : List Bool) : EvalsToInTime machine.step
    (cf (some 2) w [] buf) (some (cf (some 3) [] [] buf)) (w.length+1) := by
  induction w with
  | nil => exact PairMachine.oneStep (erase_end _)
  | cons b w ih => exact PairMachine.prepend (erase_bit b w buf) ih

def restoreRun (buf bs : List Bool) : EvalsToInTime machine.step
    (cf (some 3) bs [] buf) (some (cf none (buf.reverse++bs) [] [])) (buf.length+1) := by
  induction buf generalizing bs with
  | nil => exact PairMachine.oneStep (restore_end _)
  | cons b buf ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_bit b buf bs) (ih (b::bs))

def pairRun (x w : List Bool) : TM2OutputsInTime machine (encodePair (x,w)) (some x) (3*x.length+w.length+4) := by
  have h := headRun x.length (x++w) []
  have c := copyRun x w []
  have e := eraseRun w x.reverse
  have r := restoreRun x.reverse []
  simp only [List.append_nil] at h c
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at r
  have hc := EvalsToInTime.trans machine.step _ _ _ _ _ h c
  have er := EvalsToInTime.trans machine.step _ _ _ _ _ e r
  have all := EvalsToInTime.trans machine.step _ _ _ _ _ hc er
  have ic : initList machine (encodePair (x,w))=cf (some 0) (List.replicate x.length true++false::(x++w)) [] [] := by
    apply ext_cfg
    · rfl
    · rfl
    · intro k; fin_cases k <;> simp [initList,machine,cf,encodePair,List.append_assoc]
  have oc : haltList machine x=cf none x [] [] := by
    apply ext_cfg
    · rfl
    · rfl
    · intro k; fin_cases k <;> rfl
  change EvalsToInTime _ (initList machine _) (some (haltList machine x)) _
  rw [ic,oc]
  convert all using 1; omega

noncomputable def fstMachine : TM2ComputableInPolyTime encodePair id Prod.fst where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+4
  outputsFun := by
    rintro ⟨x,w⟩
    have run := pairRun x w
    change TM2OutputsInTime machine ((encodePair (x,w)).map id) (some (x.map id)) _
    rw [List.map_id,List.map_id]
    exact {run with steps_le_m := run.steps_le_m.trans (by simp [encodePair]; omega)}

theorem finite_fst : PolyTime encodePair id Prod.fst :=
  ⟨fstMachine,fun _ => inferInstanceAs (Finite Bool)⟩
end PathTranscript.FirstMachine

namespace PathTranscript.Automaton
open Turing TM2 StateTransition OMA.S_mo_267038

/-- Compile a deterministic finite-state Boolean scan into a machine with one Boolean stack. -/
abbrev scanner {S : Type} [Fintype S] (start : S) (next : S → Bool → S) (accept : S → Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := S × Option Bool
  initialState := (start,none)
  m _ := .pop () (fun q b => (q.1,b)) (.branch (fun q => q.2.isSome)
      (.load (fun q => (next q.1 (q.2.getD false),none)) (.goto (fun _ => ())))
      (.push () (fun q => accept q.1) (.load (fun _ => (start,none)) .halt)))

section
variable {S : Type} [Fintype S] (start : S) (next : S → Bool → S) (accept : S → Bool)

def config (q : S) (l : Option Unit) (s : List Bool) : ((scanner start next accept)).Cfg := ⟨l,(q,none),fun _ => s⟩

theorem config_ext {a b : ((scanner start next accept)).Cfg} (l : a.l=b.l) (v : a.var=b.var) (t : a.stk ()=b.stk ()) : a=b := by
  cases a; cases b; congr
  exact funext fun () => t


theorem scan_one (q : S) (b : Bool) (bs : List Bool) :
    ((scanner start next accept)).step ((config start next accept) q (some ()) (b::bs))=some ((config start next accept) (next q b) (some ()) bs) := by
  apply congrArg some
  apply config_ext <;> rfl

theorem scan_done (q : S) :
    ((scanner start next accept)).step ((config start next accept) q (some ()) [])=some ((config start next accept) start none [accept q]) := by
  apply congrArg some
  apply config_ext <;> rfl

def scan_run (q : S) (bs : List Bool) : EvalsToInTime ((scanner start next accept)).step ((config start next accept) q (some ()) bs)
    (some ((config start next accept) start none [accept (bs.foldl next q)])) (bs.length+1) := by
  induction bs generalizing q with
  | nil => exact PairMachine.oneStep (scan_done _ _ _ _)
  | cons b bs ih => exact PairMachine.prepend (scan_one _ _ _ q b bs) (ih (next q b))

noncomputable def scanMachine : TM2ComputableInPolyTime id (fun b : Bool => [b])
    (fun s : List Bool => accept (s.foldl next start)) where
  tm := (scanner start next accept)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+1
  outputsFun := by
    intro bs
    have run := scan_run start next accept start bs
    have i : initList (scanner start next accept) bs=(config start next accept) start (some ()) bs := by apply config_ext <;> rfl
    have h (b : Bool) : haltList (scanner start next accept) [b]=(config start next accept) start none [b] := by apply config_ext <;> rfl
    change EvalsToInTime ((scanner start next accept)).step (initList (scanner start next accept) (bs.map id)) (some (haltList (scanner start next accept) [accept (bs.foldl next start)])) _
    rw [List.map_id,i,h]
    simpa using run

theorem scan_poly : PolyTime id (fun b : Bool => [b]) (fun s : List Bool => accept (s.foldl next start)) :=
  ⟨scanMachine start next accept,fun _ => inferInstanceAs (Finite Bool)⟩
end

/-- A one-hot field contains exactly one true bit. -/
def oneHotStep (s : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if s=0 then 1 else 2) else s

def oneHot (xs : List Bool) := decide (xs.foldl oneHotStep 0=1)

theorem count_fold (xs : List Bool) (s : Fin 3) :
    (xs.foldl oneHotStep s).val=min 2 (s.val+xs.count true) := by
  induction xs generalizing s with
  | nil => simp; omega
  | cons b xs ih =>
    rw [List.foldl_cons,ih]
    cases b <;> fin_cases s <;> simp [oneHotStep] <;> omega

theorem hot_correct (xs : List Bool) : oneHot xs=true ↔ xs.count true=1 := by
  rw [oneHot,decide_eq_true_eq,←Fin.val_inj,count_fold]
  simp
  omega

theorem hot_poly : PolyTime id (fun b : Bool => [b]) oneHot :=
  scan_poly (0 : Fin 3) oneHotStep (fun s => decide (s=1))

theorem label_hot {n} (v : Fin n) : oneHot (bitLabel v)=true := by
  have count (l : List (Fin n)) : (l.map (fun w => decide (w=v))).count true=l.count v := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases eq : a=v <;> simp [eq,ih]
  rw [hot_correct,bitLabel,count]
  simp [(List.nodup_finRange n).count]
end PathTranscript.Automaton

namespace PathTranscript.Sync
open Turing TM2 StateTransition OMA.S_mo_267038

/-- Fold two words together, passing an absent symbol exactly when its word has ended. -/
def fold {S : Type} (next : S → Option Bool → Option Bool → S) (q : S) :
    List Bool → List Bool → S
  | [], ys => ys.foldl (fun s y => next s none (some y)) q
  | x::xs, [] => fold next (next q (some x) none) xs []
  | x::xs, y::ys => fold next (next q (some x) (some y)) xs ys

abbrev Cmd (S : Type) := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (S × Option Bool × Option Bool)

section
variable {S : Type} [Fintype S] (start : S) (next : S → Option Bool → Option Bool → S) (accept : S → Bool)

def clearGo (q : S) (i : Fin 4) : Cmd S := .load (fun _ => (q,none,none)) (.goto (fun _ => i))
def fetch (i : Fin 3) (c : Cmd S) : Cmd S := .pop i (fun s b => (s.1,b,none)) c

def program (i : Fin 4) : Cmd S := ![
  fetch 0 (.branch (fun s => s.2.1.getD false)
    (.push 1 (fun _ => true) (clearGo start 0)) (clearGo start 1)),
  fetch 1 (.branch (fun s => s.2.1.isSome)
    (fetch 0 (.push 2 (fun s => s.2.1.getD false) (clearGo start 1))) (clearGo start 2)),
  fetch 2 (.branch (fun s => s.2.1.isSome)
    (.push 1 (fun s => s.2.1.getD false) (clearGo start 2)) (clearGo start 3)),
  fetch 1 (.pop 0 (fun s b => (s.1,s.2.1,b)) (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
    (.load (fun s => (next s.1 s.2.1 s.2.2,none,none)) (.goto (fun _ => 3)))
    (.push 0 (fun s => accept s.1) (.load (fun _ => (start,none,none)) .halt))))] i

abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := S × Option Bool × Option Bool
  initialState := (start,none,none)
  m := program start next accept

def cf (s : S) (i : Option (Fin 4)) (input marks buf : List Bool) : (machine start next accept).Cfg :=
  ⟨i,(s,none,none),![input,marks,buf]⟩

theorem ext_cfg {a b : (machine start next accept).Cfg}
    (l : a.l=b.l) (v : a.var=b.var) (t : ∀ k, a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext t

theorem header_bit (xs c r : List Bool) :
    (machine start next accept).step (cf start next accept start (some 0) (true::xs) c r) =
      some (cf start next accept start (some 0) xs (true::c) r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem header_end (xs c r : List Bool) :
    (machine start next accept).step (cf start next accept start (some 0) (false::xs) c r) =
      some (cf start next accept start (some 1) xs c r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem copy_bit (b : Bool) (xs c r : List Bool) :
    (machine start next accept).step (cf start next accept start (some 1) (b::xs) (true::c) r) =
      some (cf start next accept start (some 1) xs c (b::r)) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem copy_end (xs r : List Bool) :
    (machine start next accept).step (cf start next accept start (some 1) xs [] r) =
      some (cf start next accept start (some 2) xs [] r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem restore_bit (b : Bool) (xs c r : List Bool) :
    (machine start next accept).step (cf start next accept start (some 2) xs c (b::r)) =
      some (cf start next accept start (some 2) xs (b::c) r) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem restore_end (xs c : List Bool) :
    (machine start next accept).step (cf start next accept start (some 2) xs c []) =
      some (cf start next accept start (some 3) xs c []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem both (q : S) (x y : Bool) (xs ys : List Bool) :
    (machine start next accept).step (cf start next accept q (some 3) (y::ys) (x::xs) []) =
      some (cf start next accept (next q (some x) (some y)) (some 3) ys xs []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem left (q : S) (x : Bool) (xs : List Bool) :
    (machine start next accept).step (cf start next accept q (some 3) [] (x::xs) []) =
      some (cf start next accept (next q (some x) none) (some 3) [] xs []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem right (q : S) (y : Bool) (ys : List Bool) :
    (machine start next accept).step (cf start next accept q (some 3) (y::ys) [] []) =
      some (cf start next accept (next q none (some y)) (some 3) ys [] []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

theorem finish (q : S) :
    (machine start next accept).step (cf start next accept q (some 3) [] [] []) =
      some (cf start next accept start none [accept q] [] []) := by
  apply congrArg some
  apply ext_cfg
  · rfl
  · rfl
  · intro k; fin_cases k <;> rfl

def headRun (n : ℕ) (xs cs : List Bool) : EvalsToInTime (machine start next accept).step
    (cf start next accept start (some 0) (List.replicate n true++false::xs) cs [])
    (some (cf start next accept start (some 1) xs (List.replicate n true++cs) [])) (n+1) := by
  induction n generalizing cs with
  | zero => exact PairMachine.oneStep (header_end _ _ _ _ _ _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (header_bit start next accept _ cs []) (ih (true::cs))

def copyRun (xs w buf : List Bool) : EvalsToInTime (machine start next accept).step
    (cf start next accept start (some 1) (xs++w) (List.replicate xs.length true) buf)
    (some (cf start next accept start (some 2) w [] (xs.reverse++buf))) (xs.length+1) := by
  induction xs generalizing buf with
  | nil => exact PairMachine.oneStep (copy_end _ _ _ _ _)
  | cons b xs ih =>
    simpa [List.replicate_succ,List.append_assoc] using
      PairMachine.prepend (copy_bit start next accept b (xs++w) _ buf) (ih (b::buf))

def restoreRun (w buf marks : List Bool) : EvalsToInTime (machine start next accept).step
    (cf start next accept start (some 2) w marks buf)
    (some (cf start next accept start (some 3) w (buf.reverse++marks) [])) (buf.length+1) := by
  induction buf generalizing marks with
  | nil => exact PairMachine.oneStep (restore_end _ _ _ _ _)
  | cons b buf ih =>
    simpa [List.append_assoc] using
      PairMachine.prepend (restore_bit start next accept b w marks buf) (ih (b::marks))

def scanRun (q : S) (xs ys : List Bool) : EvalsToInTime (machine start next accept).step
    (cf start next accept q (some 3) ys xs [])
    (some (cf start next accept start none [accept (fold next q xs ys)] [] [])) (max xs.length ys.length+1) := by
  induction xs generalizing ys q with
  | nil =>
    induction ys generalizing q with
    | nil => exact PairMachine.oneStep (finish _ _ _ _)
    | cons y ys ih =>
      simpa [fold] using PairMachine.prepend (right start next accept q y ys) (ih (next q none (some y)))
  | cons x xs ih =>
    cases ys with
    | nil => simpa [fold] using PairMachine.prepend (left start next accept q x xs) (ih (next q (some x) none) [])
    | cons y ys =>
      simpa [fold,Nat.succ_max_succ] using
        PairMachine.prepend (both start next accept q x y xs ys) (ih (next q (some x) (some y)) ys)

def run (x w : List Bool) : TM2OutputsInTime (machine start next accept) (encodePair (x,w))
    (some [accept (fold next start x w)]) (3*x.length+max x.length w.length+4) := by
  have h := headRun start next accept x.length (x++w) []
  have c := copyRun start next accept x w []
  have r := restoreRun start next accept w x.reverse []
  have s := scanRun start next accept start x w
  simp only [List.append_nil] at h c
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at r
  have hc := EvalsToInTime.trans _ _ _ _ _ _ h c
  have rs := EvalsToInTime.trans _ _ _ _ _ _ r s
  have all := EvalsToInTime.trans _ _ _ _ _ _ hc rs
  have i : initList (machine start next accept) (encodePair (x,w)) =
      cf start next accept start (some 0) (List.replicate x.length true++false::(x++w)) [] [] := by
    apply ext_cfg
    · rfl
    · rfl
    · intro k; fin_cases k <;> simp [initList,machine,cf,encodePair,List.append_assoc]
  have o (b : Bool) : haltList (machine start next accept) [b]=cf start next accept start none [b] [] [] := by
    apply ext_cfg
    · rfl
    · rfl
    · intro k; fin_cases k <;> rfl
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [i,o]
  convert all using 1; omega

noncomputable def scanMachine : TM2ComputableInPolyTime encodePair (fun b : Bool => [b])
    (fun p => accept (fold next start p.1 p.2)) where
  tm := machine start next accept
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+4
  outputsFun := by
    rintro ⟨x,w⟩
    have r := run start next accept x w
    change TM2OutputsInTime (machine start next accept) ((encodePair (x,w)).map id) (some [accept (fold next start x w)]) _
    rw [List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encodePair]; omega)}

theorem scan_poly : PolyTime encodePair (fun b : Bool => [b]) (fun p => accept (fold next start p.1 p.2)) :=
  ⟨scanMachine start next accept,fun _ => inferInstanceAs (Finite Bool)⟩
end

def eqStep (s : Bool) (x y : Option Bool) : Bool := s && x == y

theorem fold_eq (q : Bool) (xs ys : List Bool) : fold eqStep q xs ys = (q && xs == ys) := by
  induction xs generalizing ys q with
  | nil =>
    induction ys generalizing q with
    | nil => simp [fold]
    | cons y ys ih =>
      change fold eqStep (eqStep q none (some y)) [] ys = _
      rw [ih]
      simp [eqStep]
  | cons x xs ih =>
    cases ys with
    | nil => simp [fold,ih,eqStep]
    | cons y ys => simp [fold,ih,eqStep,Bool.and_assoc]

theorem eq_poly : PolyTime encodePair (fun b : Bool => [b]) (fun p => p.1 == p.2) := by
  simpa only [fold_eq,Bool.true_and,id_eq] using scan_poly true eqStep id

theorem vertex_comparison {n} (u v : Fin n) :
    fold eqStep true (bitLabel u) (bitLabel v) = true ↔ u=v := by
  simp only [fold_eq,Bool.true_and,beq_iff_eq]
  exact ⟨fun h => label_inj h,congrArg bitLabel⟩

theorem graph_comparison {n} (G H : SimpleGraph (Fin n)) :
    fold eqStep true (matrix G) (matrix H) = true ↔ G=H := by
  simp only [fold_eq,Bool.true_and,beq_iff_eq]
  exact ⟨fun h => matrix_inj h,congrArg matrix⟩

end PathTranscript.Sync

namespace PathTranscript
open Finset SimpleGraph OMA.S_mo_267038
noncomputable section

theorem three_edges {n} {G : SimpleGraph (Fin n)} {a : Fin 4 → Fin n} (h : IsPath G a) : (pathEdges a).card=3 := by
  have neq {i j : Fin 4} (hij : i≠j) : a i≠a j := fun eq => hij (h.1 eq)
  have ab : s(a 0,a 1)≠s(a 1,a 2) := by simp [neq (by decide : (0:Fin 4)≠1),neq (by decide : (0:Fin 4)≠2)]
  have ac : s(a 0,a 1)≠s(a 2,a 3) := by simp [neq (by decide : (0:Fin 4)≠2),neq (by decide : (0:Fin 4)≠3)]
  have bc : s(a 1,a 2)≠s(a 2,a 3) := by simp [neq (by decide : (1:Fin 4)≠2),neq (by decide : (1:Fin 4)≠3)]
  simp [pathEdges,ab,ac,bc]

theorem part_count {n} {G : SimpleGraph (Fin n)} (reg : ∀ v,(G.neighborSet v).ncard=3)
    (parts : Finset (Finset (Sym2 (Fin n)))) (valid : ∀ P∈parts,∃ a,IsPath G a ∧ P=pathEdges a)
    (cover : ∀ e∈G.edgeSet,∃! P,P∈parts ∧ e∈P) : 2*parts.card=n := by
  classical
  have edge {P} (hp : P∈parts) (e) (hm : e∈P) : e∈G.edgeSet := by
    obtain ⟨a,ok,rfl⟩ := valid _ hp
    simp only [pathEdges,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact ok.2.1
    · exact ok.2.2.1
    · exact ok.2.2.2
  have eq : parts.biUnion id=G.edgeFinset := by
    ext e
    simp only [mem_biUnion,id_eq,mem_edgeFinset]
    exact ⟨fun ⟨_,hm,sub⟩ => edge hm _ sub,fun he => (cover _ he).exists⟩
  have dis : (↑parts : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id := by
    intro P pm Q qm ne
    apply Finset.disjoint_left.mpr
    intro e ep eq
    exact ne ((cover e (edge pm e ep)).unique ⟨pm,ep⟩ ⟨qm,eq⟩)
  have count := card_biUnion dis
  rw [eq] at count
  have three (P) (hp : P∈parts) : P.card=3 := by
    obtain ⟨_,ok,rfl⟩ := valid _ hp
    exact three_edges ok
  simp only [id_eq,sum_congr rfl three,sum_const,nsmul_eq_mul] at count
  have degree (v : Fin n) : G.degree v=3 := by
    rw [←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,reg]
  have total := G.sum_degrees_eq_twice_card_edges
  simp only [degree,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change G.edgeFinset.card=parts.card*3 at count
  change n*3=2*G.edgeFinset.card at total
  omega

theorem transcript_minimum {n} {G : SimpleGraph (Fin n)} {xs ys : List (Fin 4 → Fin n)}
    (reg : ∀ v,(G.neighborSet v).ncard=3) (h : transcript G xs ys) : n≤2*ys.length := by
  let parts := ys.toFinset.image pathEdges
  have eq := part_count reg parts (fun P hp => by
    obtain ⟨a,hm,rfl⟩ := mem_image.mp hp
    exact ⟨a,h.2.1 _ (List.mem_toFinset.mp hm),rfl⟩) h.2.2
  have le : parts.card≤ys.length := card_image_le.trans (List.toFinset_card_le ys)
  omega

theorem sharp_transcript {n} {G : SimpleGraph (Fin n)} {xs : List (Fin 4 → Fin n)}
    (reg : ∀ v,(G.neighborSet v).ncard=3) (ext : Extends G xs) :
    ∃ ys, 2*ys.length=n ∧ transcript G xs ys := by
  classical
  obtain ⟨parts,req,path,cover⟩ := ext
  obtain ⟨ys,len,cert⟩ := chosen_transcript parts req path cover
  exact ⟨ys,len ▸ part_count reg parts path cover,cert⟩

theorem minimum_witness {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n))
    (h : Recognition (encode G xs)) :
    ∃ w,verifier (encode G xs) w=true ∧ w.length=n+1+3*n^2 ∧
      ∀ z,verifier (encode G xs) z=true → w.length≤z.length := by
  obtain ⟨reg,bridge,ext⟩ := (recognition_encode _ _).mp h
  obtain ⟨ys,exactN,cert⟩ := sharp_transcript reg ext
  refine ⟨encode G ys,(verifier_exact _ _).mpr ⟨n,G,xs,ys,rfl,rfl,reg,bridge,cert⟩,?_,?_⟩
  · rw [code_length]
    nlinarith only [congrArg (·*n) exactN]
  · intro z accepted
    obtain ⟨m,H,qs,ps,word,rfl,regular,_,trans⟩ := (verifier_exact _ _).mp accepted
    rw [dissect,dissect] at word
    obtain ⟨rfl,_⟩ := prefix_free m n _ _ word
    have lower := transcript_minimum regular trans
    have len : ys.length≤ps.length := by omega
    rw [code_length,code_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _

theorem linear_witness (x : List Bool) :
    Recognition x ↔ ∃ w,w.length≤3*x.length ∧ verifier x w=true := by
  constructor
  · rintro h
    obtain ⟨n,G,xs,rfl,reg,bridge,parts⟩ := h
    obtain ⟨w,ok,size,_⟩ := minimum_witness G xs ⟨_,G,xs,rfl,reg,bridge,parts⟩
    exact ⟨w,by rw [size,code_length]; nlinarith only [Nat.zero_le (xs.length*(4*n))],ok⟩
  · rintro ⟨w,_,ok⟩
    obtain ⟨n,G,xs,ys,rfl,_,reg,bridge,cert⟩ := (verifier_exact _ _).mp ok
    exact ⟨_,G,xs,rfl,reg,bridge,transcript_sound cert⟩
end
end PathTranscript

namespace PathTranscript.Records
open Turing TM2 StateTransition

/-- Every record ends in a delimiter, including an empty record. -/
def pack {A : Type} (xs : List (List A)) : List (Option A) :=
  xs.flatMap (fun x => x.map some ++ [none])

theorem pack_length {A : Type} (xs : List (List A)) : (pack xs).length = (xs.map List.length).sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x.map some ++ [none]) ++ pack xs).length=_
    simp [ih]; omega

inductive Tape | input | buffer | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.buffer,.archive,.output},fun x => by cases x <;> decide⟩
inductive Stage | scan | loadRecord | collect | reverseOutput deriving DecidableEq
instance : Fintype Stage := ⟨{.scan,.loadRecord,.collect,.reverseOutput},fun x => by cases x <;> decide⟩

section
variable (m : FinTM2)
abbrev A := m.Γ m.k₀
abbrev B := m.Γ m.k₁
abbrev K := m.K ⊕ Tape
abbrev Label := m.Λ ⊕ Stage
abbrev alphabet : K m → Type
  | .inl k => m.Γ k
  | .inr .input => Option (A m)
  | .inr .buffer => A m
  | .inr .archive | .inr .output => Option (B m)

structure Mem where
  inner : m.σ
  readInput : Option (Option (A m)) := none
  readA : Option (A m) := none
  readB : Option (B m) := none
  readOutput : Option (Option (B m)) := none

local instance innerState : Fintype m.σ := m.σFin
local instance inputFintype : Fintype (A m) := m.Γk₀Fin
local instance labels : Fintype m.Λ := m.ΛFin
local instance stackKeys : Fintype m.K := m.kFin

instance [Fintype (B m)] : Fintype (Mem m) :=
  Fintype.ofEquiv (m.σ × Option (Option (A m)) × Option (A m) × Option (B m) × Option (Option (B m)))
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
     fun x => (x.inner,x.readInput,x.readA,x.readB,x.readOutput),fun _ => rfl,fun _ => rfl⟩

abbrev Cmd := TM2.Stmt (alphabet m) (Label m) (Mem m)
def resetMem (s : m.σ) : Mem m := {inner := s}
def jump (dest : Label m) : Cmd m := .load (fun _ => resetMem m m.initialState) (.goto (fun _ => dest))

/-- The caller leaves its input suffix and accumulated output on disjoint stackStore. -/
def call : m.Stmt → Cmd m
  | .push k f q => .push (.inl k) (fun s => f s.inner) (call q)
  | .peek k f q => .peek (.inl k) (fun s a => {s with inner := f s.inner a}) (call q)
  | .pop k f q => .pop (.inl k) (fun s a => {s with inner := f s.inner a}) (call q)
  | .load f q => .load (fun s => {s with inner := f s.inner}) (call q)
  | .branch f p q => .branch (fun s => f s.inner) (call p) (call q)
  | .goto f => .goto (fun s => .inl (f s.inner))
  | .halt => .goto (fun _ => .inr .collect)

def program [Inhabited (A m)] : Label m → Cmd m
  | .inl l => call m (m.m l)
  | .inr .scan =>
    .pop (.inr .input) (fun s t => {s with readInput := t})
      (.branch (fun s => s.readInput.isSome)
        (.branch (fun s => s.readInput.join.isSome)
          (.push (.inr .buffer) (fun s => s.readInput.join.getD default) (jump m (.inr .scan)))
          (jump m (.inr .loadRecord)))
        (jump m (.inr .reverseOutput)))
  | .inr .loadRecord =>
    .pop (.inr .buffer) (fun s a => {s with readA := a})
      (.branch (fun s => s.readA.isSome)
        (.push (.inl m.k₀) (fun s => s.readA.getD default) (jump m (.inr .loadRecord)))
        (jump m (.inl m.main)))
  | .inr .collect =>
    .pop (.inl m.k₁) (fun s b => {s with readB := b})
      (.branch (fun s => s.readB.isSome)
        (.push (.inr .archive) Mem.readB (jump m (.inr .collect)))
        (.push (.inr .archive) (fun _ => none) (jump m (.inr .scan))))
  | .inr .reverseOutput =>
    .pop (.inr .archive) (fun s t => {s with readOutput := t})
      (.branch (fun s => s.readOutput.isSome)
        (.push (.inr .output) (fun s => s.readOutput.join) (jump m (.inr .reverseOutput)))
        (.load (fun _ => resetMem m m.initialState) .halt))

abbrev machine [Inhabited (A m)] [Fintype (B m)] : FinTM2 where
  K := K m
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := alphabet m
  Γk₀Fin := inferInstanceAs (Fintype (Option (A m)))
  Λ := Label m
  main := .inr .scan
  σ := Mem m
  initialState := resetMem m m.initialState
  m := program m

def stackStore (inner : ∀ k,List (m.Γ k)) (input : List (Option (A m))) (buffer : List (A m))
    (archive output : List (Option (B m))) : ∀ k,List (alphabet m k)
  | .inl k => inner k
  | .inr .input => input
  | .inr .buffer => buffer
  | .inr .archive => archive
  | .inr .output => output

def cfg [Inhabited (A m)] [Fintype (B m)] (label : Option (Label m)) (v : m.σ) (inner : ∀ k,List (m.Γ k))
    (input : List (Option (A m))) (buffer : List (A m)) (archive output : List (Option (B m))) :
    (machine m).Cfg := ⟨label,resetMem m v,stackStore m inner input buffer archive output⟩

theorem stack_update (s : ∀ k,List (m.Γ k)) (x b a y) (k : m.K) (w : List (m.Γ k)) :
    Function.update (stackStore m s x b a y) (.inl k) w = stackStore m (Function.update s k w) x b a y := by
  funext i
  cases i with
  | inl j =>
    by_cases h : j=k
    · subst j; simp [stackStore,Function.update]
    · simp [Function.update,stackStore,h]
  | inr j => cases j <;> simp [stackStore,Function.update]
end
end PathTranscript.Records

namespace PathTranscript.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def during (input : List (Option (A m))) (archive : List (Option (B m))) (c : m.Cfg) : (machine m).Cfg :=
  cfg m (some (c.l.elim (.inr .collect) Sum.inl)) c.var c.stk input [] archive []

theorem call_aux (x : List (Option (A m))) (a : List (Option (B m))) (cmd : m.Stmt)
    (v : m.σ) (s : ∀ k,List (m.Γ k)) :
    TM2.stepAux (call m cmd) (resetMem m v) (stackStore m s x [] a []) = during m x a (TM2.stepAux cmd v s) := by
  induction cmd generalizing v s with
  | push k f q ih =>
    exact (congrArg (TM2.stepAux (call m q) (resetMem m v)) (stack_update m s x [] a [] k (f v::s k))).trans (ih _ _)
  | pop k f q ih =>
    exact (congrArg (TM2.stepAux (call m q) (resetMem m (f v (s k).head?))) (stack_update m s x [] a [] k (s k).tail)).trans (ih _ _)
  | peek k f q ih =>
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ip iq =>
    cases e : f v <;> simp [call,TM2.stepAux,resetMem,e]
    · exact iq _ _
    · exact ip _ _
  | goto | halt => rfl

theorem call_step (x : List (Option (A m))) (a : List (Option (B m))) (c d : m.Cfg) (h : m.step c=some d) :
    (machine m).step (during m x a c)=some (during m x a d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some d at h
    cases h
    exact congrArg some (call_aux m x a _ v s)

/-- A successful run can be embedded even when its final configuration returns to a caller. -/
def liftRun {X Y : Type} {f : X → Option X} {g : Y → Option Y} (tr : X → Y)
    (one : ∀ x y,f x=some y → g (tr x)=some (tr y)) {x y : X} {n : ℕ}
    (h : EvalsToInTime f x (some y) n) : EvalsToInTime g (tr x) (some (tr y)) n := by
  have aux (k : ℕ) (u v : X) (e : (flip Option.bind f)^[k] (some u)=some v) :
      (flip Option.bind g)^[k] (some (tr u))=some (tr v) := by
    induction k generalizing u v with
    | zero => exact congrArg (Option.map tr) e
    | succ k ih =>
      rw [Function.iterate_succ_apply] at e ⊢
      change (flip Option.bind f)^[k] (f u)=some v at e
      change (flip Option.bind g)^[k] (g (tr u))=some (tr v)
      cases z : f u with
      | none =>
        rw [z] at e
        have nil : (flip Option.bind f)^[k] none=none := by
          clear ih e
          induction k with
          | zero => rfl
          | succ k hi => rw [Function.iterate_succ_apply]; exact hi
        rw [nil] at e
        cases e
      | some u' =>
        rw [one u u' z]
        exact ih u' v (by rwa [z] at e)
  exact ⟨⟨h.steps,aux _ _ _ h.evals_in_steps⟩,h.steps_le_m⟩

def invoke (x : List (Option (A m))) (a : List (Option (B m))) (raw : List (A m)) (out : List (B m)) (n : ℕ)
    (h : TM2OutputsInTime m raw (some out) n) :
    EvalsToInTime (machine m).step (during m x a (initList m raw)) (some (during m x a (haltList m out))) n :=
  liftRun (during m x a) (call_step m x a) h

end PathTranscript.Records

namespace PathTranscript.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def emptyInner : ∀ k,List (m.Γ k) := fun _ => []
def onlyStack (k : m.K) (w : List (m.Γ k)) := Function.update (emptyInner m) k w

omit [Inhabited (A m)] [Fintype (B m)] in
theorem only_at (k : m.K) (w : List (m.Γ k)) : onlyStack m k w k=w := Function.update_self ..

omit [Inhabited (A m)] [Fintype (B m)] in
theorem only_empty (k : m.K) : onlyStack m k []=emptyInner m := by
  funext j; by_cases e : j=k
  · subst j; simp [onlyStack,Function.update,emptyInner]
  · simp [onlyStack,Function.update,e,emptyInner]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem buffer_update (r : ∀ k,List (m.Γ k)) (x b a y) (buf : List (A m)) :
    Function.update (stackStore m r x b a y) (.inr .buffer) buf=stackStore m r x buf a y := by
  funext i; rcases i with k|t
  · rfl
  · cases t <;> rfl

omit [Inhabited (A m)] [Fintype (B m)] in
theorem archive_update (r : ∀ k,List (m.Γ k)) (x b a y) (acc : List (Option (B m))) :
    Function.update (stackStore m r x b a y) (.inr .archive) acc=stackStore m r x b acc y := by
  funext i; rcases i with k|t
  · rfl
  · cases t <;> rfl

def scanCfg (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .scan)) m.initialState (emptyInner m) x b a []

def loadCfg (x : List (Option (A m))) (b w : List (A m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .loadRecord)) m.initialState (onlyStack m m.k₀ w) x b a []

def collectCfg (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .collect)) m.initialState (onlyStack m m.k₁ w) x [] a []

def drainCfg (a y : List (Option (B m))) :=
  cfg m (some (.inr .reverseOutput)) m.initialState (emptyInner m) [] [] a y

theorem cfg_ext {c d : (machine m).Cfg} (code : c.l=d.l) (memory : c.var=d.var)
    (tapes : ∀ k,c.stk k=d.stk k) : c=d := by
  cases c; cases d; congr; exact funext tapes

theorem scan_one (s : A m) (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    (machine m).step (scanCfg m (some s::x) b a)=some (scanCfg m x (s::b) a) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem scan_sep (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    (machine m).step (scanCfg m (none::x) b a)=some (loadCfg m x b [] a) := by
  unfold loadCfg
  rw [only_empty]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem scan_done (a : List (Option (B m))) :
    (machine m).step (scanCfg m [] [] a)=some (drainCfg m a []) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem load_one (s : A m) (x : List (Option (A m))) (b w : List (A m)) (a : List (Option (B m))) :
    (machine m).step (loadCfg m x (s::b) w a)=some (loadCfg m x b (s::w) a) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  let r := onlyStack m m.k₀ w
  change (Function.update (Function.update (stackStore m r x (s::b) a []) (.inr .buffer) b)
    (.inl m.k₀) (s::r m.k₀)) k = stackStore m (onlyStack m m.k₀ (s::w)) x b a [] k
  rw [buffer_update,stack_update,show r m.k₀=w from only_at ..]
  unfold r onlyStack
  rw [Function.update_idem]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem init_store (w : List (A m)) : (initList m w).stk=onlyStack m m.k₀ w := by
  funext j; by_cases h : j=m.k₀
  · subst j; simp [initList,onlyStack,Function.update]
  · simp [initList,onlyStack,emptyInner,Function.update,h]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem halt_store (w : List (B m)) : (haltList m w).stk=onlyStack m m.k₁ w := by
  funext j; by_cases h : j=m.k₁
  · subst j; simp [haltList,onlyStack,Function.update]
  · simp [haltList,onlyStack,emptyInner,Function.update,h]

theorem load_done (x : List (Option (A m))) (w : List (A m)) (a : List (Option (B m))) :
    (machine m).step (loadCfg m x [] w a)=some (during m x a (initList m w)) := by
  unfold during
  rw [init_store]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem returned (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :
    during m x a (haltList m w)=collectCfg m x w a := by unfold during collectCfg; rw [halt_store]; rfl

theorem collect_one (s : B m) (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :
    (machine m).step (collectCfg m x (s::w) a)=some (collectCfg m x w (some s::a)) := by
  let r := onlyStack m m.k₁ (s::w)
  have top : stackStore m r x [] a [] (.inl m.k₁)=s::w := only_at ..
  change some (TM2.stepAux (program m (.inr .collect)) (resetMem m m.initialState) (stackStore m r x [] a []))=_
  simp only [program,TM2.stepAux,top,jump]
  apply congrArg some
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m r x [] a []) (.inl m.k₁) w)
    (.inr .archive) (some s::a)) k=stackStore m (onlyStack m m.k₁ w) x [] (some s::a) [] k
  rw [stack_update,archive_update]
  unfold r onlyStack
  rw [Function.update_idem]

theorem collect_done (x : List (Option (A m))) (a : List (Option (B m))) :
    (machine m).step (collectCfg m x [] a)=some (scanCfg m x [] (none::a)) := by
  unfold collectCfg
  rw [only_empty]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m (emptyInner m) x [] a []) (.inl m.k₁) [])
    (.inr .archive) (none::a)) k=stackStore m (emptyInner m) x [] (none::a) [] k
  rw [stack_update,archive_update,show Function.update (emptyInner m) m.k₁ []=emptyInner m from only_empty ..]

theorem drain_one (s : Option (B m)) (a y : List (Option (B m))) :
    (machine m).step (drainCfg m (s::a) y)=some (drainCfg m a (s::y)) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem drain_done (y : List (Option (B m))) :
    (machine m).step (drainCfg m [] y)=some (haltList (machine m) y) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem start (x : List (Option (A m))) : initList (machine m) x=scanCfg m x [] [] := by
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl
end PathTranscript.Records

namespace PathTranscript.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def scanRun (w : List (A m)) (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m (w.map some ++ none::x) b a)
      (some (loadCfg m x (w.reverse++b) [] a)) (w.length+1) := by
  induction w generalizing b with
  | nil => exact PairMachine.oneStep (scan_sep m x b a)
  | cons s w ih =>
    simpa only [List.map_cons,List.cons_append,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (scan_one m s (w.map some++none::x) b a) (ih (s::b))

def loadRun (b : List (A m)) (x : List (Option (A m))) (w : List (A m)) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (loadCfg m x b w a)
      (some (during m x a (initList m (b.reverse++w)))) (b.length+1) := by
  induction b generalizing w with
  | nil => exact PairMachine.oneStep (load_done m x w a)
  | cons s b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (load_one m s x b w a) (ih (s::w))

def collectRun (w : List (B m)) (x : List (Option (A m))) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (collectCfg m x w a)
      (some (scanCfg m x [] (none::(w.map some).reverse++a))) (w.length+1) := by
  induction w generalizing a with
  | nil => exact PairMachine.oneStep (collect_done m x a)
  | cons s w ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.length_cons]
      using PairMachine.prepend (collect_one m s x w a) (ih (some s::a))

def drainRun (a y : List (Option (B m))) :
    EvalsToInTime (machine m).step (drainCfg m a y)
      (some (haltList (machine m) (a.reverse++y))) (a.length+1) := by
  induction a generalizing y with
  | nil => exact PairMachine.oneStep (drain_done m y)
  | cons s a ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (drain_one m s a y) (ih (s::y))

def recordCost (inLen outLen bound : ℕ) := 2*inLen+outLen+bound+3

def recordRun (w : List (A m)) (v : List (B m)) (k : ℕ) (runs : TM2OutputsInTime m w (some v) k)
    (x : List (Option (A m))) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m ((w.map some++[none])++x) [] a)
      (some (scanCfg m x [] (((v.map some++[none]).reverse)++a))) (recordCost w.length v.length k) := by
  have s := scanRun m w x [] a
  simp only [List.append_nil] at s
  have l := loadRun m w.reverse x [] a
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at l
  have t := invoke m x a w v k runs
  rw [returned] at t
  have startCall := EvalsToInTime.trans _ _ _ _ _ _ s l
  have called := EvalsToInTime.trans _ _ _ _ _ _ startCall t
  have all := EvalsToInTime.trans _ _ _ _ _ _ called (collectRun m v x a)
  have eq : recordCost w.length v.length k = v.length+1+(k+(w.length+1+(w.length+1))) := by unfold recordCost; omega
  rw [eq]
  simpa [List.append_assoc] using all

section
variable {D : Type} (input : D → List (A m)) (output : D → List (B m)) (bound : D → ℕ)
    (run : ∀ z,TM2OutputsInTime m (input z) (some (output z)) (bound z))

def sumCost (ds : List D) := (ds.map (fun z => recordCost (input z).length (output z).length (bound z))).sum

include run in
def streamRun (ds : List D) (acc : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m (pack (ds.map input)) [] acc)
      (some (drainCfg m ((pack (ds.map output)).reverse++acc) [])) (sumCost m input output bound ds+1) := by
  induction ds generalizing acc with
  | nil => exact PairMachine.oneStep (scan_done m acc)
  | cons d ds ih =>
    let block := recordRun m (input d) (output d) _ (run d) (pack (ds.map input)) acc
    have tail := ih (((output d).map some++[none]).reverse++acc)
    have combine := EvalsToInTime.trans _ _ _ _ _ _ block tail
    simpa [pack,sumCost,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using combine

include run in
def fullRun (ds : List D) :
    TM2OutputsInTime (machine m) (pack (ds.map input)) (some (pack (ds.map output)))
      (sumCost m input output bound ds+(pack (ds.map output)).length+2) := by
  have s := streamRun m input output bound run ds []
  simp only [List.append_nil] at s
  have d := drainRun m (pack (ds.map output)).reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at d
  have combine := EvalsToInTime.trans _ _ _ _ _ _ s d
  rw [← start] at combine
  change EvalsToInTime _ _ (some _) _
  convert combine using 1; omega
end
end PathTranscript.Records

namespace PathTranscript.Records
open Turing StateTransition

def framed {D A : Type} (code : D → List A) (ds : List D) := pack (ds.map code)

theorem framed_cons {D A : Type} (code : D → List A) (d : D) (ds : List D) :
    framed code (d::ds) = (code d).map some ++ none::framed code ds := by
  change (((code d).map some++[none])++pack (ds.map code))=_
  rw [List.append_assoc]; rfl

theorem framed_size {D A : Type} (code : D → List A) (d : D) (ds : List D) :
    (framed code (d::ds)).length=(code d).length+(framed code ds).length+1 := by
  simp [framed_cons,Nat.add_assoc]

theorem count_bound {D A : Type} (code : D → List A) (ds : List D) : ds.length≤(framed code ds).length := by
  change _≤(pack _).length
  simp [pack_length]

theorem element_bound {D A : Type} (code : D → List A) (ds : List D) (d : D) (mem : d∈ds) :
    (code d).length≤(framed code ds).length := by
  induction ds with
  | nil => cases mem
  | cons a ds ih =>
    rw [framed_size]
    rcases List.mem_cons.mp mem with rfl|inside
    · omega
    · have h := ih inside; omega

theorem map_frame {D A B : Type} (code : D → List A) (f : A → B) (ds : List D) :
    (framed code ds).map (Option.map f) = framed (fun d => (code d).map f) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [framed_cons,List.map_append,List.map_cons,Option.map_none,List.map_map,ih]; rfl

theorem natEvalMono (p : Polynomial ℕ) {x y : ℕ} (h : x≤y) : p.eval x≤p.eval y := by
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun n _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n))

noncomputable def mapTime (p q : Polynomial ℕ) : Polynomial ℕ := Polynomial.X*(2*Polynomial.X+2*q+p+4)+2

section
variable {D : Type} (m : FinTM2) (input : D → List (A m)) (output : D → List (B m)) (time : D → ℕ)

theorem uniform (ds : List D) (n t b : ℕ)
    (inside : ∀ d∈ds,(input d).length≤n ∧ time d≤t ∧ (output d).length≤b) :
    sumCost m input output time ds + (framed output ds).length ≤ ds.length*(2*n+2*b+t+4) := by
  induction ds with
  | nil => simp [sumCost,framed,pack]
  | cons a ds ih =>
    have ha := inside a (by simp)
    have rest := ih (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    change recordCost _ _ _+sumCost m input output time ds + (framed output (a::ds)).length≤_
    rw [framed_size,List.length_cons,Nat.succ_mul]
    unfold recordCost
    omega

theorem packed_bound (ds : List D) (p q : Polynomial ℕ) (ht : ∀ d,time d≤p.eval (input d).length)
    (hy : ∀ d,(output d).length≤q.eval (input d).length) :
    sumCost m input output time ds+(framed output ds).length+2 ≤ (mapTime p q).eval (framed input ds).length := by
  let n := (framed input ds).length
  have h (d : D) (hd : d∈ds) := element_bound input ds d hd
  have r := uniform m input output time ds n (p.eval n) (q.eval n)
    (fun d hd => ⟨h d hd,(ht d).trans (natEvalMono p (h d hd)),(hy d).trans (natEvalMono q (h d hd))⟩)
  have bound := r.trans (Nat.mul_le_mul_right _ (count_bound input ds))
  simpa [mapTime,n] using Nat.add_le_add_right bound 2
end

/-- Apply a polynomial-time word machine independently to every terminated input record.
Arbitrary encodings are supported and records can have different lengths, including zero. -/
noncomputable def mapMachine {D E A' B' : Type} [Inhabited A'] [Fintype B']
    {ea : D → List A'} {eb : E → List B'} {f : D → E} (M : TM2ComputableInPolyTime ea eb f)
    (q : Polynomial ℕ) (outBound : ∀ d,(eb (f d)).length≤q.eval (ea d).length) :
    TM2ComputableInPolyTime (framed ea) (framed eb) (List.map f) := by
  letI : Inhabited (A M.tm) := ⟨M.inputAlphabet.symm default⟩
  letI : Fintype (B M.tm) := Fintype.ofEquiv B' M.outputAlphabet.symm
  let inp (d : D) := (ea d).map M.inputAlphabet.invFun
  let out (d : D) := (eb (f d)).map M.outputAlphabet.invFun
  let time (d : D) := M.time.eval (ea d).length
  refine { tm := machine M.tm, inputAlphabet := M.inputAlphabet.optionCongr, outputAlphabet := M.outputAlphabet.optionCongr,
           time := mapTime M.time q, outputsFun := ?_ }
  intro ds
  have r := fullRun M.tm inp out time M.outputsFun ds
  have limit := packed_bound M.tm inp out time ds M.time q (by intro d; simp [time,inp])
    (by intro d; simpa [out,inp] using outBound d)
  change TM2OutputsInTime (machine M.tm) ((framed ea ds).map (Option.map M.inputAlphabet.invFun))
    (some ((framed eb (ds.map f)).map (Option.map M.outputAlphabet.invFun))) _
  rw [map_frame,map_frame]
  have o : framed (fun d => (eb d).map M.outputAlphabet.invFun) (ds.map f)=framed out ds := by
    simp [framed,List.map_map,out,Function.comp_def]
  rw [o]
  have size : (framed inp ds).length=(framed ea ds).length := by
    rw [← map_frame ea M.inputAlphabet.invFun ds,List.length_map]
  rw [size] at limit
  exact {r with steps_le_m := r.steps_le_m.trans limit}

end PathTranscript.Records

namespace PathTranscript.Records
open Turing OMA.S_mo_267038

theorem machine_finite (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (all : ∀ k,Finite (m.Γ k)) :
    ∀ k,Finite ((machine m).Γ k) := by
  rintro (k|t)
  · exact all k
  · cases t with
    | input => let _ := all m.k₀; exact inferInstanceAs (Finite (Option (A m)))
    | buffer => exact all m.k₀
    | archive | output => exact inferInstanceAs (Finite (Option (B m)))

/-- An unbounded batch of equality queries on binary labels or graph matrices. Every answer
is returned as a separate one-bit record, including the answer for two empty inputs. -/
noncomputable def comparisonMachine : TM2ComputableInPolyTime (framed encodePair)
    (framed (fun b : Bool => [b])) (List.map (fun p : List Bool × List Bool => p.1==p.2)) := by
  let cmp := Sync.scanMachine true Sync.eqStep id
  have raw := mapMachine cmp 1 (by intro z; simp)
  simpa only [Sync.fold_eq,Bool.true_and,id_eq] using raw

theorem label_batch {n : ℕ} (xs : List (Fin n × Fin n)) :
    (xs.map (fun z => bitLabel z.1 == bitLabel z.2)) = xs.map (fun z => decide (z.1=z.2)) := by
  apply List.map_congr_left
  intro p _
  by_cases e : p.1=p.2
  · simp [e]
  · have ne : bitLabel p.1≠bitLabel p.2 := fun h => e (label_inj h)
    simp [e,ne]

theorem matrix_batch_exact {n : ℕ} (xs : List (SimpleGraph (Fin n) × SimpleGraph (Fin n))) :
    (xs.map (fun z => matrix z.1 == matrix z.2)).all id=true ↔ ∀ p∈xs,p.1=p.2 := by
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,id_eq,beq_iff_eq]
  exact forall_congr' (fun p => forall_congr' (fun _ => ⟨fun h => matrix_inj h,congrArg matrix⟩))

end PathTranscript.Records

namespace PathTranscript.Focus
open Turing TM2 StateTransition

/-- Marking one position retains every other input letter and its order. -/
abbrev Mark (A : Type) := A × Bool
def clear {A : Type} (a : A) : Mark A := (a,false)
def chosen {A : Type} (a : A) : Mark A := (a,true)

def rowsFrom {A : Type} (pre : List A) : List A → List (List (Mark A))
  | [] => []
  | x::xs => (pre.map clear ++ chosen x :: xs.map clear) :: rowsFrom (pre++[x]) xs

def rows {A : Type} (xs : List A) := rowsFrom [] xs

theorem rows_count {A : Type} (pre xs : List A) : (rowsFrom pre xs).length=xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (pre++[x]))

theorem rows_size {A : Type} (pre xs : List A) :
    (Records.pack (rowsFrom pre xs)).length=xs.length*(pre.length+xs.length+1) := by
  induction xs generalizing pre with
  | nil => simp [rowsFrom,Records.pack]
  | cons x xs ih =>
    change (((pre.map clear++chosen x::xs.map clear).map some++[none])++Records.pack (rowsFrom (pre++[x]) xs)).length=_
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,ih]
    ring

inductive Tape | input | back | front | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.back,.front,.archive,.output},fun k => by cases k <;> decide⟩
inductive Stage | start | load | restore | scan | wipe | drain deriving DecidableEq
instance : Fintype Stage := ⟨{.start,.load,.restore,.scan,.wipe,.drain},fun k => by cases k <;> decide⟩

abbrev alphabet (A : Type) : Tape → Type
  | .input => A
  | .back | .front => Mark A
  | .archive | .output => Option (Mark A)

structure Mem (A : Type) where
  carry : Bool := false
  raw : Option A := none
  letter : Option (Mark A) := none
  token : Option (Option (Mark A)) := none

instance {A : Type} [Fintype A] : Fintype (Mem A) :=
  Fintype.ofEquiv (Bool × Option A × Option (Mark A) × Option (Option (Mark A)))
    ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun s => (s.carry,s.raw,s.letter,s.token),fun _ => rfl,fun _ => rfl⟩

abbrev Cmd (A : Type) := TM2.Stmt (alphabet A) Stage (Mem A)
def clean (A : Type) (b : Bool) : Mem A := {carry:=b}
def jump {A : Type} (l : Stage) (f : Mem A → Bool := fun _ => false) : Cmd A :=
  .load (fun s => clean A (f s)) (.goto (fun _ => l))
def stop {A : Type} : Cmd A := .load (fun _ => clean A false) .halt

def program (A : Type) [Inhabited A] : Stage → Cmd A
  | .start => .pop .input (fun s x => {s with raw:=x})
    (.branch (fun s => s.raw.isSome) (.push .back (fun s => chosen (s.raw.getD default)) (jump .load)) stop)
  | .load => .pop .input (fun s x => {s with raw:=x})
    (.branch (fun s => s.raw.isSome) (.push .back (fun s => clear (s.raw.getD default)) (jump .load)) (jump .restore))
  | .restore => .pop .back (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome) (.push .front (fun s => s.letter.getD default) (jump .restore)) (jump .scan))
  | .scan => .pop .front (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome)
      (.push .archive (fun s => s.letter)
        (.push .back (fun s => ((s.letter.getD default).1,s.carry))
          (jump .scan (fun s => (s.letter.getD default).2))))
      (.push .archive (fun _ => none) (.branch Mem.carry (jump .wipe) (jump .restore))))
  | .wipe => .pop .back (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome) (jump .wipe) (jump .drain))
  | .drain => .pop .archive (fun s t => {s with token:=t})
    (.branch (fun s => s.token.isSome) (.push .output (fun s => s.token.join) (jump .drain)) stop)

abbrev machine (A : Type) [Fintype A] [Inhabited A] : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet A
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Stage
  main := .start
  σ := Mem A
  initialState := clean A false
  m := program A

section
variable {A : Type} [Fintype A] [Inhabited A]

def cfg (l : Option Stage) (flag : Bool) (input : List A) (back front : List (Mark A))
    (archive output : List (Option (Mark A))) : (machine A).Cfg :=
  ⟨l,clean A flag,fun k => match k with
    | .input => input | .back => back | .front => front | .archive => archive | .output => output⟩

theorem cfg_ext {u v : (machine A).Cfg} (l : u.l=v.l) (s : u.var=v.var) (h : ∀ k,u.stk k=v.stk k) : u=v := by
  cases u; cases v; congr; exact funext h

theorem start_empty : (machine A).step (cfg (some .start) false [] [] [] [] []) =
    some (cfg none false [] [] [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem start_one (a : A) (xs : List A) : (machine A).step (cfg (some .start) false (a::xs) [] [] [] []) =
    some (cfg (some .load) false xs [chosen a] [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem load_one (a : A) (xs : List A) (b) : (machine A).step (cfg (some .load) false (a::xs) b [] [] []) =
    some (cfg (some .load) false xs (clear a::b) [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem load_done (b : List (Mark A)) : (machine A).step (cfg (some .load) false [] b [] [] []) =
    some (cfg (some .restore) false [] b [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem restore_one (m : Mark A) (b f t) : (machine A).step (cfg (some .restore) false [] (m::b) f t []) =
    some (cfg (some .restore) false [] b (m::f) t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem restore_done (f : List (Mark A)) (t) : (machine A).step (cfg (some .restore) false [] [] f t []) =
    some (cfg (some .scan) false [] [] f t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem scan_one (flag : Bool) (m : Mark A) (b f t) : (machine A).step (cfg (some .scan) flag [] b (m::f) t []) =
    some (cfg (some .scan) m.2 [] ((m.1,flag)::b) f (some m::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem row_done (b : List (Mark A)) (t) : (machine A).step (cfg (some .scan) false [] b [] t []) =
    some (cfg (some .restore) false [] b [] (none::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem last_done (b : List (Mark A)) (t) : (machine A).step (cfg (some .scan) true [] b [] t []) =
    some (cfg (some .wipe) false [] b [] (none::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem wipe_one (m : Mark A) (b t) : (machine A).step (cfg (some .wipe) false [] (m::b) [] t []) =
    some (cfg (some .wipe) false [] b [] t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem wipe_done (t : List (Option (Mark A))) : (machine A).step (cfg (some .wipe) false [] [] [] t []) =
    some (cfg (some .drain) false [] [] [] t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem drain_one (m : Option (Mark A)) (t o) : (machine A).step (cfg (some .drain) false [] [] [] (m::t) o) =
    some (cfg (some .drain) false [] [] [] t (m::o)) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem drain_done (o : List (Option (Mark A))) : (machine A).step (cfg (some .drain) false [] [] [] [] o) =
    some (cfg none false [] [] [] [] o) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

end
end PathTranscript.Focus


namespace PathTranscript.Focus
open StateTransition Turing

variable {A : Type} [Fintype A] [Inhabited A]

def loadRun (xs : List A) (b : List (Mark A)) :
    EvalsToInTime (machine A).step (cfg (some .load) false xs b [] [] [])
      (some (cfg (some .restore) false [] ((xs.map clear).reverse++b) [] [] [])) (xs.length+1) := by
  induction xs generalizing b with
  | nil => exact PairMachine.oneStep (load_done b)
  | cons a xs ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (load_one a xs b) (ih (clear a::b))

def restoreRun (b f : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .restore) false [] b f t [])
      (some (cfg (some .scan) false [] [] (b.reverse++f) t [])) (b.length+1) := by
  induction b generalizing f with
  | nil => exact PairMachine.oneStep (restore_done f t)
  | cons a b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (restore_one a b f t) (ih (a::f))

def shift (carry : Bool) : List (Mark A) → List (Mark A)
  | [] => []
  | a::xs => (a.1,carry)::shift a.2 xs

def lastFlag (carry : Bool) : List (Mark A) → Bool
  | [] => carry
  | a::xs => lastFlag a.2 xs

def scanRun (flag : Bool) (f b : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .scan) flag [] b f t [])
      (some (cfg (some (if lastFlag flag f then .wipe else .restore)) false []
        ((shift flag f).reverse++b) [] (none::(f.map some).reverse++t) [])) (f.length+1) := by
  induction f generalizing flag b t with
  | nil => cases flag with
    | false => exact PairMachine.oneStep (row_done b t)
    | true => exact PairMachine.oneStep (last_done b t)
  | cons a f ih =>
    have shifted : (shift flag (a::f)).reverse++b =
        (shift a.2 f).reverse++((a.1,flag)::b) := by simp [shift,List.append_assoc]
    have archived : (none::((a::f).map some).reverse)++t =
        (none::(f.map some).reverse)++some a::t := by simp [List.append_assoc]
    rw [shifted,archived]
    exact PairMachine.prepend (scan_one flag a b f t) (ih a.2 ((a.1,flag)::b) (some a::t))

def wipeRun (b : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .wipe) false [] b [] t [])
      (some (cfg (some .drain) false [] [] [] t [])) (b.length+1) := by
  induction b with
  | nil => exact PairMachine.oneStep (wipe_done t)
  | cons a b ih => exact PairMachine.prepend (wipe_one a b t) ih

def drainRun (t o : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .drain) false [] [] [] t o)
      (some (cfg none false [] [] [] [] (t.reverse++o))) (t.length+1) := by
  induction t generalizing o with
  | nil => exact PairMachine.oneStep (drain_done o)
  | cons a t ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (drain_one a t o) (ih (a::o))

end PathTranscript.Focus


namespace PathTranscript.Focus
open StateTransition Turing

def marked {A : Type} (pre : List A) (x : A) (xs : List A) :=
  pre.map clear ++ chosen x :: xs.map clear

theorem marked_len {A : Type} (pre : List A) (x : A) (xs : List A) :
    (marked pre x xs).length=pre.length+xs.length+1 := by simp [marked]; omega

theorem shift_clear {A : Type} (xs : List A) : shift false (xs.map clear)=xs.map clear := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (clear x::·) ih

theorem tail_clear {A : Type} (xs : List A) : lastFlag false (xs.map clear)=false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem shift_end {A : Type} (pre : List A) (x : A) :
    shift false (marked pre x [])=(pre++[x]).map clear := by
  induction pre with
  | nil => rfl
  | cons p pre ih => exact congrArg (clear p::·) ih

theorem flag_end {A : Type} (pre : List A) (x : A) : lastFlag false (marked pre x [])=true := by
  induction pre with
  | nil => rfl
  | cons p pre ih => exact ih

theorem shift_next {A : Type} (pre : List A) (x y : A) (xs : List A) :
    shift false (marked pre x (y::xs))=marked (pre++[x]) y xs := by
  induction pre with
  | nil => exact congrArg (fun ys => clear x::chosen y::ys) (shift_clear xs)
  | cons p pre ih => exact congrArg (clear p::·) ih

theorem flag_next {A : Type} (pre : List A) (x y : A) (xs : List A) : lastFlag false (marked pre x (y::xs))=false := by
  induction pre with
  | nil => exact tail_clear xs
  | cons p pre ih => exact ih

def block {A : Type} (m : List (Mark A)) := m.map some++[none]

theorem stack_block {A : Type} (m : List (Mark A)) (t : List (Option (Mark A))) :
    none::(m.map some).reverse++t=(block m).reverse++t := by simp [block]

def cycles (size remaining : ℕ) := 2*(size+1)*remaining

variable {A : Type} [Fintype A] [Inhabited A]

/-- Starting at the current focus, visit every remaining position and leave the
completed, reversed archive ready for its final pass. -/
def rowsRun (pre : List A) (x : A) (xs : List A) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .scan) false [] [] (marked pre x xs) t [])
      (some (cfg (some .drain) false [] [] [] ((Records.pack (rowsFrom pre (x::xs))).reverse++t) []))
      (cycles (pre.length+xs.length+1) (xs.length+1)) := by
  induction xs generalizing pre x t with
  | nil =>
    let m := marked pre x []
    have s := scanRun false m [] t
    rw [show lastFlag false m=true from flag_end _ _,if_pos rfl,List.append_nil,stack_block] at s
    have w := wipeRun (shift false m).reverse ((block m).reverse++t)
    have both := EvalsToInTime.trans _ _ _ _ _ _ s w
    have l : (shift false m).length=pre.length+1 := by rw [show shift false m=_ from shift_end pre x]; simp
    have n : m.length=pre.length+1 := by simp [m,marked]
    rw [List.length_reverse,l,n] at both
    simpa [cycles,rowsFrom,Records.pack,block,m,marked,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,two_mul] using both
  | cons y xs ih =>
    let m := marked pre x (y::xs)
    let newRow := marked (pre++[x]) y xs
    have s := scanRun false m [] t
    rw [show lastFlag false m=false from flag_next _ _ _ _,if_neg (by decide : false≠true),List.append_nil,stack_block,
      show shift false m=newRow from shift_next _ _ _ _] at s
    have r := restoreRun newRow.reverse [] ((block m).reverse++t)
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
    have sr := EvalsToInTime.trans _ _ _ _ _ _ s r
    have tail := ih (pre++[x]) y ((block m).reverse++t)
    have result := EvalsToInTime.trans _ _ _ _ _ _ sr tail
    have eq : (Records.pack (rowsFrom pre (x::y::xs))).reverse++t =
        (Records.pack (rowsFrom (pre++[x]) (y::xs))).reverse++((block m).reverse++t) := by
      change (block m++Records.pack (rowsFrom (pre++[x]) (y::xs))).reverse++t=_
      rw [List.reverse_append,List.append_assoc]
    rw [eq]
    have cost : cycles (pre.length+(y::xs).length+1) ((y::xs).length+1) =
        cycles ((pre++[x]).length+xs.length+1) (xs.length+1)+(newRow.length+1+(m.length+1)) := by
      simp only [cycles,m,newRow,marked_len,List.length_append,List.length_cons,List.length_nil]
      ring
    rw [cost]
    exact result

end PathTranscript.Focus


namespace PathTranscript.Focus
open Turing StateTransition

theorem initial_config {A : Type} [Fintype A] [Inhabited A] (xs : List A) :
    initList (machine A) xs=cfg (some .start) false xs [] [] [] [] := by
  refine cfg_ext rfl rfl ?_
  intro k; cases k <;> rfl

theorem halted_config {A : Type} [Fintype A] [Inhabited A] (o : List (Option (Mark A))) :
    haltList (machine A) o=cfg none false [] [] [] [] o := by
  refine cfg_ext rfl rfl ?_
  intro k; cases k <;> rfl

/-- The machine makes three linear passes for each position and two setup passes. -/
def budget (n : ℕ) := (3*n+2)*(n+1)+1

def fullRun {A : Type} [Fintype A] [Inhabited A] (xs : List A) :
    TM2OutputsInTime (machine A) xs (some (Records.pack (rows xs))) (budget xs.length) := by
  change EvalsToInTime (machine A).step (initList (machine A) xs) (some (haltList (machine A) (Records.pack (rows xs)))) _
  rw [initial_config,halted_config]
  cases xs with
  | nil =>
    have h := PairMachine.oneStep (start_empty (A:=A))
    exact {h with steps_le_m := h.steps_le_m.trans (by decide : 1≤budget 0)}
  | cons x xs =>
    let firstRow := marked [] x xs
    have l := PairMachine.prepend (start_one x xs) (loadRun xs [chosen x])
    have back : (xs.map clear).reverse++[chosen x]=firstRow.reverse := by simp [firstRow,marked]
    rw [back] at l
    have r := restoreRun firstRow.reverse [] []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
    have prefixRun := EvalsToInTime.trans _ _ _ _ _ _ l r
    let bits := Records.pack (rowsFrom [] (x::xs))
    have main := rowsRun [] x xs []
    simp only [List.append_nil,List.length_nil,Nat.zero_add] at main
    have toArchive := EvalsToInTime.trans _ _ _ _ _ _ prefixRun main
    have last := drainRun bits.reverse []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at last
    have complete := EvalsToInTime.trans _ _ _ _ _ _ toArchive last
    have n : firstRow.length=xs.length+1 := by simp [firstRow,marked]
    have b : bits.length=(xs.length+1)*(xs.length+1+1) := by
      simp [bits,rows_size]
    change EvalsToInTime _ _ (some (cfg none false [] [] [] [] bits)) _
    convert complete using 1
    simp only [budget,cycles,n,b,List.length_cons]
    ring

noncomputable def compiler (A : Type) [Fintype A] [Inhabited A] :
    TM2ComputableInPolyTime id Records.pack (@rows A) where
  tm := machine A
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (3*Polynomial.X+2)*(Polynomial.X+1)+1
  outputsFun := by
    intro xs
    simpa [budget] using fullRun xs

theorem finite_work (A : Type) [Fintype A] [Inhabited A] (k : (machine A).K) : Finite ((machine A).Γ k) := by
  cases k with
  | input => exact inferInstanceAs (Finite A)
  | back | front => exact inferInstanceAs (Finite (Mark A))
  | archive | output => exact inferInstanceAs (Finite (Option (Mark A)))

end PathTranscript.Focus


namespace PathTranscript.Focus

/-- Out-of-range indices leave the whole word unmarked. Valid indices name
positions independently of duplicate input letters. -/
def point {A : Type} : List A → ℕ → List (Mark A)
  | [],_ => []
  | x::xs,0 => chosen x::xs.map clear
  | x::xs,n+1 => clear x::point xs n

theorem length_point {A : Type} (xs : List A) (n : ℕ) : (point xs n).length=xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with
    | zero => simp [point]
    | succ n => exact congrArg Nat.succ (ih n)

theorem point_get {A : Type} (xs : List A) (n : ℕ) (i : Fin xs.length) :
    (point xs n).get ⟨i.val,by rw [length_point]; exact i.isLt⟩ = (xs.get i,decide (i.val=n)) := by
  induction xs generalizing n with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases n <;> rfl
    · cases n with
      | zero => simp [point,clear,List.get_eq_getElem]
      | succ n =>
        change (point xs n).get _=(xs.get j,decide (j.val+1=n+1))
        simpa only [Nat.succ.injEq] using ih n j

theorem rows_index {A : Type} (pre xs : List A) :
    rowsFrom pre xs=(List.range xs.length).map (fun i => pre.map clear++point xs i) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    change (pre.map clear++chosen x::xs.map clear)::rowsFrom (pre++[x]) xs=_
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro n _
    simp [point,List.append_assoc]

theorem rows_positions {A : Type} (xs : List A) : rows xs=(List.finRange xs.length).map (fun i => point xs i.val) := by
  rw [rows,rows_index]
  simp only [List.map_nil,List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

end PathTranscript.Focus


namespace PathTranscript.IterMachine
open Turing TM2 StateTransition Records

/-- The caller reads an initial word and a unary budget. Each delimiter requests a
further application of the inner machine, with the previous output as the new input. -/
def packed {X : Type} (w : List X) (n : ℕ) := w.map some++List.replicate n none

section
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

def program : Label m → Cmd m
  | .inl l => call m (m.m l)
  | .inr .scan => Records.program m (.inr .scan)
  | .inr .loadRecord => Records.program m (.inr .loadRecord)
  | .inr .collect =>
    .peek (.inr .input) (fun s x => {s with readInput := x})
      (.branch (fun s => s.readInput.isSome)
        (.pop (.inl m.k₁) (fun s b => {s with readB := b})
          (.branch (fun s => s.readB.isSome)
            (.push (.inr .buffer) (fun s => again (s.readB.getD (again.symm default))) (jump m (.inr .collect)))
            (.pop (.inr .input) (fun s _ => s) (jump m (.inr .loadRecord)))))
        (.load (fun _ => resetMem m m.initialState) .halt))
  | .inr .reverseOutput =>
    .pop (.inr .buffer) (fun s b => {s with readA := b})
      (.branch (fun s => s.readA.isSome)
        (.push (.inl m.k₁) (fun s => again.symm (s.readA.getD default)) (jump m (.inr .reverseOutput)))
        (.load (fun _ => resetMem m m.initialState) .halt))

abbrev machine : FinTM2 := {Records.machine m with k₁ := .inl m.k₁, m := program m again}

def returnCfg (x : List (Option (A m))) (w : List (B m)) (acc : List (A m)) :=
  cfg m (some (.inr .collect)) m.initialState (onlyStack m m.k₁ w) x acc [] []

def copyCfg (b : List (A m)) (w : List (B m)) :=
  cfg m (some (.inr .reverseOutput)) m.initialState (onlyStack m m.k₁ w) [] b [] []

theorem start (x : List (Option (A m))) : initList (machine m again) x=scanCfg m x [] [] := by
  apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem finish (w : List (B m)) : cfg m none m.initialState (onlyStack m m.k₁ w) [] [] [] []=
    haltList (machine m again) w := by
  apply cfg_ext m <;> try rfl
  rintro (k|t)
  · by_cases h : k=m.k₁
    · subst k; simp [cfg,stackStore,onlyStack,haltList,Function.update]
    · simp [cfg,stackStore,onlyStack,haltList,Function.update,h,emptyInner]
  · cases t <;> rfl

theorem scan_letter (a : A m) (x : List (Option (A m))) (b : List (A m)) :
    (machine m again).step (scanCfg m (some a::x) b [])=some (scanCfg m x (a::b) []) := Records.scan_one m a x b []

theorem scan_mark (x : List (Option (A m))) (b : List (A m)) :
    (machine m again).step (scanCfg m (none::x) b [])=some (loadCfg m x b [] []) := Records.scan_sep m x b []

theorem scan_empty (b : List (A m)) : (machine m again).step (scanCfg m [] b [])=some (copyCfg m b []) := by
  unfold copyCfg
  rw [only_empty]
  apply congrArg some; apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem load_letter (a : A m) (x : List (Option (A m))) (b w : List (A m)) :
    (machine m again).step (loadCfg m x (a::b) w [])=some (loadCfg m x b (a::w) []) := Records.load_one m a x b w []

theorem begin_call (x : List (Option (A m))) (w : List (A m)) :
    (machine m again).step (loadCfg m x [] w [])=some (during m x [] (initList m w)) := Records.load_done m x w []

theorem inner_step (x : List (Option (A m))) (u v : m.Cfg) (h : m.step u=some v) :
    (machine m again).step (during m x [] u)=some (during m x [] v) := by
  obtain ⟨l,s,stk⟩ := u
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) s stk)=some v at h
    cases h
    exact congrArg some (Records.call_aux m x [] _ s stk)

def invoke (x : List (Option (A m))) (w : List (A m)) (v : List (B m)) (t : ℕ)
    (ok : TM2OutputsInTime m w (some v) t) :
    EvalsToInTime (machine m again).step (during m x [] (initList m w)) (some (returnCfg m x v [])) t := by
  have h := Records.liftRun (during m x []) (inner_step m again x) ok
  rw [Records.returned] at h
  exact h

end
end PathTranscript.IterMachine


namespace PathTranscript.IterMachine
open Turing TM2 StateTransition Records
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

theorem move_letter (a : B m) (x : List (Option (A m))) (out : List (B m)) (acc : List (A m)) :
    (machine m again).step (returnCfg m (none::x) (a::out) acc)=some (returnCfg m (none::x) out (again a::acc)) := by
  let r := onlyStack m m.k₁ (a::out)
  have top : stackStore m r (none::x) acc [] [] (.inl m.k₁)=a::out := only_at ..
  change some (TM2.stepAux (program m again (.inr .collect)) (resetMem m m.initialState) (stackStore m r (none::x) acc [] []))=_
  have inp : stackStore m r (none::x) acc [] [] (.inr .input)=none::x := rfl
  simp only [program,TM2.stepAux,inp,top,jump]
  apply congrArg some
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m r (none::x) acc [] []) (.inl m.k₁) out)
    (.inr .buffer) (again a::acc)) k=stackStore m (onlyStack m m.k₁ out) (none::x) (again a::acc) [] [] k
  rw [stack_update,buffer_update]
  unfold r onlyStack
  rw [Function.update_idem]

theorem next_call (x : List (Option (A m))) (acc : List (A m)) :
    (machine m again).step (returnCfg m (none::x) [] acc)=some (loadCfg m x acc [] []) := by
  unfold returnCfg loadCfg
  rw [only_empty,only_empty]
  apply congrArg some; apply cfg_ext m <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m (emptyInner m) (none::x) acc [] []) (.inl m.k₁) [])
    (.inr .input) x) k = stackStore m (emptyInner m) x acc [] [] k
  rw [stack_update]
  have empty : Function.update (emptyInner m) m.k₁ []=emptyInner m := only_empty m m.k₁
  rw [empty]
  rcases k with k|t
  · rfl
  · cases t <;> rfl

theorem final_return (out : List (B m)) :
    (machine m again).step (returnCfg m [] out [])=some (haltList (machine m again) out) := by
  rw [←finish m again]
  rfl

theorem copy_letter (a : A m) (b : List (A m)) (out : List (B m)) :
    (machine m again).step (copyCfg m (a::b) out)=some (copyCfg m b (again.symm a::out)) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  let r := onlyStack m m.k₁ out
  change (Function.update (Function.update (stackStore m r [] (a::b) [] []) (.inr .buffer) b)
    (.inl m.k₁) (again.symm a::r m.k₁)) k=stackStore m (onlyStack m m.k₁ (again.symm a::out)) [] b [] [] k
  rw [buffer_update,stack_update,show r m.k₁=out from only_at ..]
  unfold r onlyStack
  rw [Function.update_idem]

theorem copy_final (out : List (B m)) :
    (machine m again).step (copyCfg m [] out)=some (haltList (machine m again) out) := by
  rw [←finish m again]
  apply congrArg some; apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

def scanRun (w : List (A m)) (suffix : List (Option (A m))) (acc : List (A m)) :
    EvalsToInTime (machine m again).step (scanCfg m (w.map some++suffix) acc [])
      (some (scanCfg m suffix (w.reverse++acc) [])) w.length := by
  induction w generalizing acc with
  | nil => exact EvalsToInTime.refl _ _
  | cons a w ih =>
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (scan_letter m again a (w.map some++suffix) acc) (ih (a::acc))

def loadRun (b : List (A m)) (suffix : List (Option (A m))) (w : List (A m)) :
    EvalsToInTime (machine m again).step (loadCfg m suffix b w [])
      (some (during m suffix [] (initList m (b.reverse++w)))) (b.length+1) := by
  induction b generalizing w with
  | nil => exact PairMachine.oneStep (begin_call m again suffix w)
  | cons a b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (load_letter m again a suffix b w) (ih (a::w))

def copyRun (b : List (A m)) (out : List (B m)) :
    EvalsToInTime (machine m again).step (copyCfg m b out)
      (some (haltList (machine m again) ((b.map again.symm).reverse++out))) (b.length+1) := by
  induction b generalizing out with
  | nil => exact PairMachine.oneStep (copy_final m again out)
  | cons a b ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (copy_letter m again a b out) (ih (again.symm a::out))

def moveRun (out : List (B m)) (x : List (Option (A m))) (acc : List (A m)) :
    EvalsToInTime (machine m again).step (returnCfg m (none::x) out acc)
      (some (loadCfg m x ((out.map again).reverse++acc) [] [])) (out.length+1) := by
  induction out generalizing acc with
  | nil => exact PairMachine.oneStep (next_call m again x acc)
  | cons a out ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (move_letter m again a x out acc) (ih (again a::acc))

end PathTranscript.IterMachine


namespace PathTranscript.IterMachine
open Turing TM2 StateTransition Records
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

def chain {X : Type} {f : X → Option X} {x y z : X} {a b : ℕ}
    (u : EvalsToInTime f x (some y) a) (v : EvalsToInTime f y (some z) b) :
    EvalsToInTime f x (some z) (b+a) := EvalsToInTime.trans _ _ _ _ _ _ u v

def scanPositive (w : List (A m)) (suffix : List (Option (A m))) :
    EvalsToInTime (machine m again).step (scanCfg m (w.map some++none::suffix) [] [])
      (some (loadCfg m suffix w.reverse [] [])) (w.length+1) := by
  let a := IterMachine.scanRun m again w (none::suffix) []
  simp only [List.append_nil] at a
  let result := chain a (PairMachine.oneStep (scan_mark m again suffix w.reverse))
  simpa only [Nat.add_comm] using result

def launch (w : List (A m)) (out : List (B m)) (t : ℕ) (ok : TM2OutputsInTime m w (some out) t)
    (suffix : List (Option (A m))) :
    EvalsToInTime (machine m again).step (loadCfg m suffix w.reverse [] [])
      (some (returnCfg m suffix out [])) (t+(w.length+1)) := by
  have load := IterMachine.loadRun m again w.reverse suffix []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at load
  exact chain load (IterMachine.invoke m again suffix w out t ok)

def zeroRun (w : List (A m)) :
    TM2OutputsInTime (machine m again) (packed w 0) (some (w.map again.symm)) (2*w.length+2) := by
  have a := IterMachine.scanRun m again w [] []
  simp only [List.append_nil] at a
  have c := copyRun m again w.reverse []
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have whole := chain a (PairMachine.prepend (scan_empty m again w.reverse) c)
  change EvalsToInTime _ (initList _ _) _ _
  rw [start]
  simp only [packed,List.replicate_zero,List.append_nil]
  exact {whole with steps_le_m := whole.steps_le_m.trans (by omega)}

def cost {D : Type} (size time : D → ℕ) (f : D → D) : ℕ → D → ℕ
  | 0, _ => 1
  | k+1, d => 2*size d+2+time d+cost size time f k (f d)

section
variable {D : Type} (input : D → List (A m)) (out : D → List (B m)) (f : D → D) (t : D → ℕ)
  (same : ∀ d,(out d).map again=input d)
  (run : ∀ d,TM2OutputsInTime m (input d) (some (out (f d))) (t d))

include same run in
def remaining (k : ℕ) (d : D) :
    EvalsToInTime (machine m again).step (returnCfg m (List.replicate k none) (out d) [])
      (some (haltList (machine m again) (out (f^[k] d)))) (cost (fun d => (input d).length) t f k d) := by
  induction k generalizing d with
  | zero => exact PairMachine.oneStep (final_return m again (out d))
  | succ k ih =>
    let suffix : List (Option (A m)) := List.replicate k none
    have step := moveRun m again (out d) suffix []
    rw [same,List.append_nil] at step
    have l := launch m again _ _ _ (run d) suffix
    have result := chain (chain step l) (ih (f d))
    have len : (out d).length=(input d).length := by simpa using congrArg List.length (same d)
    rw [Function.iterate_succ_apply,List.replicate_succ]
    exact {result with steps_le_m := result.steps_le_m.trans (by dsimp [cost]; omega)}

include same run in
def positiveRun (k : ℕ) (d : D) :
    TM2OutputsInTime (machine m again) (packed (input d) (k+1)) (some (out (f^[k+1] d)))
      (cost (fun d => (input d).length) t f (k+1) d) := by
  let suffix : List (Option (A m)) := List.replicate k none
  let initial := scanPositive m again (input d) suffix
  let called := launch m again _ _ _ (run d) suffix
  let more := remaining m again input out f t same run k (f d)
  let result := chain (chain initial called) more
  change EvalsToInTime _ (initList _ _) _ _
  rw [start,packed,List.replicate_succ,Function.iterate_succ_apply]
  exact {result with steps_le_m := result.steps_le_m.trans (by dsimp [cost]; omega)}

end
end PathTranscript.IterMachine


namespace PathTranscript.IterMachine
open Turing TM2 StateTransition Records

theorem boundCost {D : Type} (size t : D → ℕ) (f : D → D) (p : Polynomial ℕ)
    (small : ∀ d,size (f d) ≤ size d) (timed : ∀ d,t d≤p.eval (size d)) (k : ℕ) (d : D) (n : ℕ) (hd : size d≤n) :
    cost size t f k d≤1+k*(2*n+2+p.eval n) := by
  induction k generalizing d with
  | zero => simp [cost]
  | succ k ih =>
    have more := ih (f d) ((small d).trans hd)
    have time := (timed d).trans (natEvalMono p hd)
    rw [cost,Nat.succ_mul k (2*n+2+p.eval n)]
    omega

noncomputable def iterationTime (p : Polynomial ℕ) :=
  2*Polynomial.X+3+Polynomial.X*(2*Polynomial.X+2+p)

def coding {D X : Type} (e : D → List X) (d : D × ℕ) := packed (e d.1) d.2

/-- Unary iteration of a polynomial-time transformation whose state encoding never grows.
The initial state is returned on zero iterations. The time bound includes the cost of
reinitializing the entire inner machine and transferring its output at every iteration. -/
noncomputable def compiler {D X : Type} [Fintype X] [Inhabited X] {e : D → List X} {f : D → D}
    (M : TM2ComputableInPolyTime e e f) (small : ∀ d,(e (f d)).length≤(e d).length) :
    TM2ComputableInPolyTime (coding e) e (fun p => f^[p.2] p.1) := by
  letI : Inhabited (A M.tm) := ⟨M.inputAlphabet.symm default⟩
  letI : Fintype (B M.tm) := Fintype.ofEquiv X M.outputAlphabet.symm
  let again := M.outputAlphabet.trans M.inputAlphabet.symm
  let input (d : D) := (e d).map M.inputAlphabet.invFun
  let out (d : D) := (e d).map M.outputAlphabet.invFun
  let t (d : D) := M.time.eval (e d).length
  have same (d : D) : (out d).map again=input d := by
    simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have back (d : D) : (input d).map again.symm=out d := by
    simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  refine {tm := machine M.tm again, inputAlphabet := M.inputAlphabet.optionCongr,
          outputAlphabet := M.outputAlphabet, time := iterationTime M.time,outputsFun := ?_}
  rintro ⟨d,k⟩
  have framing : (coding e (d,k)).map (Option.map M.inputAlphabet.invFun)=packed (input d) k := by
    simp [coding,packed,List.map_map,input,Function.comp_def]
  change TM2OutputsInTime (machine M.tm again) ((coding e (d,k)).map (Option.map M.inputAlphabet.invFun))
    (some (out (f^[k] d))) _
  rw [framing]
  have length : (coding e (d,k)).length=(e d).length+k := by simp [coding,packed]
  rw [length]
  have initial : (input d).length=(e d).length := List.length_map ..
  cases k with
  | zero =>
    have z := zeroRun M.tm again (input d)
    rw [back] at z
    refine {z with steps_le_m := z.steps_le_m.trans ?_}
    simp only [iterationTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Nat.add_zero,initial]
    omega
  | succ k =>
    have result := positiveRun M.tm again input out f t same M.outputsFun k d
    let n := (e d).length+(k+1)
    have within : (input d).length≤n := by dsimp [n]; omega
    have lt : k+1≤n := Nat.le_add_left _ _
    have limit := boundCost (fun d => (input d).length) t f M.time
      (fun d => by simpa [input] using small d) (fun d => by simp [input,t]) (k+1) d n within
    have prod := Nat.mul_le_mul_right (2*n+2+M.time.eval n) lt
    refine {result with steps_le_m := result.steps_le_m.trans (limit.trans ?_)}
    change 1+(k+1)*(2*n+2+M.time.eval n)≤(iterationTime M.time).eval n
    simp only [iterationTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega

end PathTranscript.IterMachine


/-- The entire semantic obligation for H1 is discharged by the executable verifier. -/
theorem PathTranscript.verifier_machine
    (cost : OMA.S_mo_267038.PolyTime OMA.S_mo_267038.encodePair (fun b => [b])
      (fun p => PathTranscript.verifier p.1 p.2)) : OMA.R_mo_267038_R2.H1 :=
  ⟨_,cost,PathTranscript.verifier_exact⟩

theorem OMA.solution : OMA.R_mo_267038_R2.H4 := PathTranscript.short_witness
