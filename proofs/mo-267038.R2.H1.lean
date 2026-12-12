import OMAReductions.R_mo_267038_R2
import Mathlib

/-! A finite-alphabet polynomial-time verifier for the registered path transcript.
The machine library, word comparisons and bounded graph search below use Mathlib. -/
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

namespace PathExtension.PairMachine
open StateTransition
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
end PathExtension.PairMachine

namespace PathExtension.Frame
open Turing TM2 StateTransition OMA.S_mo_267038

/-- The certificate is the first field in the separator encoding used by CLRS-Lean. -/
def separated (p : List Bool × List Bool) : List (Option Bool) :=
  p.2.map some ++ [none] ++ p.1.map some

inductive Tape | input | marks | buffer | output deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.input,.marks,.buffer,.output}, by intro k; cases k <;> decide⟩

theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    (l : a.l=b.l) (v : a.var=b.var) (s : ∀ k, a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext s

namespace ToSeparator
open Tape
abbrev alphabet : Tape → Type
  | output => Option Bool
  | _ => Bool

abbrev Cmd := TM2.Stmt alphabet (Fin 5) (Option Bool)
def jump (i : Fin 5) : Cmd := .load (fun _ => none) (.goto (fun _ => i))
def prog (i : Fin 5) : Cmd := ![
  .pop input (fun _ x => x) (.branch (fun x => x.getD false) (.push marks (fun _ => true) (jump 0)) (jump 1)),
  .pop marks (fun _ x => x) (.branch Option.isSome
    (.pop input (fun _ x => x) (.push buffer (fun x => x.getD false) (jump 1))) (jump 2)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 2)) (.push output (fun _ => none) (jump 3))),
  .pop input (fun _ x => x) (.branch Option.isSome (.push buffer (fun x => x.getD false) (jump 3)) (jump 4)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 4)) (.load (fun _ => none) .halt))] i

abbrev machine : FinTM2 where
  K := Tape
  k₀ := input
  k₁ := output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

def cf (i : Option (Fin 5)) (xs cs rs : List Bool) (out : List (Option Bool)) : machine.Cfg :=
  ⟨i,none,fun | input => xs | marks => cs | buffer => rs | output => out⟩

theorem head_bit (xs cs : List Bool) : machine.step (cf (some 0) (true::xs) cs [] []) =
    some (cf (some 0) xs (true::cs) [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem head_end (xs cs : List Bool) : machine.step (cf (some 0) (false::xs) cs [] []) =
    some (cf (some 1) xs cs [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_x (b : Bool) (xs cs rs : List Bool) : machine.step (cf (some 1) (b::xs) (true::cs) rs []) =
    some (cf (some 1) xs cs (b::rs) []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_end (xs rs : List Bool) : machine.step (cf (some 1) xs [] rs []) =
    some (cf (some 2) xs [] rs []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_x (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] (b::rs) out) =
    some (cf (some 2) w [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem separator (w : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] [] out) =
    some (cf (some 3) w [] [] (none::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_w (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) (b::w) [] rs out) =
    some (cf (some 3) w [] (b::rs) out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch_w (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) [] [] rs out) =
    some (cf (some 4) [] [] rs out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_w (b : Bool) (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 4) [] [] (b::rs) out) =
    some (cf (some 4) [] [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem finish (out : List (Option Bool)) : machine.step (cf (some 4) [] [] [] out) =
    some (cf none [] [] [] out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

def header (n : ℕ) (xs cs : List Bool) : EvalsToInTime machine.step
    (cf (some 0) (List.replicate n true++false::xs) cs [] [])
    (some (cf (some 1) xs (List.replicate n true++cs) [] [])) (n+1) := by
  induction n generalizing cs with
  | zero => exact PairMachine.oneStep (head_end _ _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (head_bit _ cs) (ih (true::cs))

def stageX (x w rs : List Bool) : EvalsToInTime machine.step
    (cf (some 1) (x++w) (List.replicate x.length true) rs [])
    (some (cf (some 2) w [] (x.reverse++rs) [])) (x.length+1) := by
  induction x generalizing rs with
  | nil => exact PairMachine.oneStep (copy_end _ _)
  | cons b xs ih =>
    simpa [List.replicate_succ,List.append_assoc] using
      PairMachine.prepend (copy_x b (xs++w) _ rs) (ih (b::rs))

def emitX (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 2) w [] rs out) (some (cf (some 3) w [] [] (none::(rs.reverse.map some++out)))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (separator _ _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_x b w rs out) (ih (some b::out))

def stageW (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 3) w [] rs out) (some (cf (some 4) [] [] (w.reverse++rs) out)) (w.length+1) := by
  induction w generalizing rs with
  | nil => exact PairMachine.oneStep (switch_w _ _)
  | cons b w ih =>
    simpa [List.append_assoc] using PairMachine.prepend (copy_w b w rs out) (ih (b::rs))

def emitW (rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 4) [] [] rs out) (some (cf none [] [] [] (rs.reverse.map some++out))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (finish _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_w b rs out) (ih (some b::out))

def run (x w : List Bool) : TM2OutputsInTime machine (encodePair (x,w)) (some (separated (x,w)))
    (3*x.length+2*w.length+5) := by
  have a := header x.length (x++w) []
  have b := stageX x w []
  have c := emitX w x.reverse []
  have d := stageW w [] (none::x.map some)
  have e := emitW w.reverse (none::x.map some)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d e
  have ab := EvalsToInTime.trans _ _ _ _ _ _ a b
  have abc := EvalsToInTime.trans _ _ _ _ _ _ ab c
  have de := EvalsToInTime.trans _ _ _ _ _ _ d e
  have all := EvalsToInTime.trans _ _ _ _ _ _ abc de
  have i : initList machine (encodePair (x,w)) =
      cf (some 0) (List.replicate x.length true++false::(x++w)) [] [] [] := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change encodePair (x,w) = _
      simp [encodePair,cf,List.append_assoc]
  have o : haltList machine (separated (x,w)) = cf none [] [] [] (w.map some++none::x.map some) := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change separated (x,w) = _
      simp [separated,cf,List.append_assoc]
  change EvalsToInTime _ (initList machine _) (some (haltList machine _)) _
  rw [i,o]
  convert all using 1; omega

noncomputable def compiler : TM2ComputableInPolyTime encodePair separated id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Option Bool)
  time := 2*Polynomial.X+5
  outputsFun := by
    rintro ⟨x,w⟩
    have r := run x w
    change TM2OutputsInTime machine ((encodePair (x,w)).map id) (some ((separated (x,w)).map id)) _
    rw [List.map_id,List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encodePair]; omega)}

end ToSeparator
end PathExtension.Frame

/-! Restrict the working alphabets of a Mathlib TM2 to the finitely many symbols it can
push. Retain all input and output letters so the alphabet equivalences are preserved. -/
namespace PathExtension.FiniteAlphabet
open Turing TM2 StateTransition
noncomputable section
open scoped Classical

section Instructions
variable {K Λ σ : Type} {Γ : K → Type} [Fintype σ]

/-- Every symbol a syntactic push instruction could write at any control state. -/
def writes : Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f q => Finset.univ.image (fun v => ⟨k,f v⟩) ∪ writes q
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => writes q ∪ writes r
  | .goto _ | .halt => ∅

variable (P : Finset (Sigma Γ))
abbrev Letter (k : K) := { x : Γ k // (⟨k,x⟩ : Sigma Γ) ∈ P }

instance letterFinite (k : K) : Finite (Letter P k) :=
  Finite.of_injective (fun x : Letter P k => (⟨⟨k,x.1⟩,x.2⟩ : P)) (by
    intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h))

def restrict : (q : Stmt Γ Λ σ) → writes q ⊆ P → Stmt (Letter P) Λ σ
  | .push k f q,h => .push k
      (fun v => ⟨f v,h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))⟩)
      (restrict q (Finset.Subset.trans Finset.subset_union_right h))
  | .peek k f q,h => .peek k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .pop k f q,h => .pop k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .load f q,h => .load f (restrict q h)
  | .branch f q r,h => .branch f (restrict q (Finset.Subset.trans Finset.subset_union_left h))
      (restrict r (Finset.Subset.trans Finset.subset_union_right h))
  | .goto f,_ => .goto f
  | .halt,_ => .halt

def eraseStacks (s : ∀ k, List (Letter P k)) (k : K) : List (Γ k) := (s k).map Subtype.val

def erase (c : TM2.Cfg (Letter P) Λ σ) : TM2.Cfg Γ Λ σ := ⟨c.l,c.var,eraseStacks P c.stk⟩

omit [Fintype σ] in
theorem erase_injective : Function.Injective (erase (Λ := Λ) (σ := σ) P) := by
  intro a b e
  cases a with | mk al av a =>
    cases b with | mk bl bv b =>
      obtain ⟨rfl,rfl,h⟩ := TM2.Cfg.mk.inj e
      congr
      funext k
      exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun h k)

variable [DecidableEq K]

theorem erase_update (s : ∀ k, List (Letter P k)) (j : K) (t : List (Letter P j)) :
    eraseStacks P (Function.update s j t) = Function.update (eraseStacks P s) j (t.map Subtype.val) := by
  funext k
  by_cases h : k=j
  · subst k; simp [eraseStacks]
  · simp [eraseStacks, Function.update_of_ne h]

theorem restrict_step (q : Stmt Γ Λ σ) (h : writes q ⊆ P) (v : σ) (s : ∀ k, List (Letter P k)) :
    erase P (TM2.stepAux (restrict P q h) v s) = TM2.stepAux q v (eraseStacks P s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [restrict,TM2.stepAux,ih,erase_update,List.map_cons]
    rfl
  | peek k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h]
    cases e : s k <;> simp [eraseStacks,e]
  | pop k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h,erase_update]
    cases e : s k <;> simp [eraseStacks,e]
  | load f q ih => exact ih _ _ _
  | branch f q r iq ir =>
    cases hfv : f v <;> simp [restrict,TM2.stepAux,hfv,iq,ir]
  | goto f => rfl
  | halt => rfl
end Instructions

section Bundle
variable (tm : FinTM2) [outFin : Fintype (tm.Γ tm.k₁)]
local instance stateFintype (t : FinTM2) : Fintype t.σ := t.σFin
local instance labelFintype (t : FinTM2) : Fintype t.Λ := t.ΛFin
local instance inputFintype (t : FinTM2) : Fintype (t.Γ t.k₀) := t.Γk₀Fin

def palette : Finset (Sigma tm.Γ) :=
  (Finset.univ.biUnion fun l => writes (tm.m l)) ∪
    Finset.univ.image (fun x : tm.Γ tm.k₀ => ⟨tm.k₀,x⟩) ∪
    Finset.univ.image (fun y : tm.Γ tm.k₁ => ⟨tm.k₁,y⟩)

theorem writes_sub (l : tm.Λ) : writes (tm.m l) ⊆ palette tm := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩))

theorem input_mem (x : tm.Γ tm.k₀) : (⟨tm.k₀,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))

theorem output_mem (x : tm.Γ tm.k₁) : (⟨tm.k₁,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

def compact : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := Letter (palette tm)
  Γk₀Fin := Fintype.ofFinite _
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  m l := restrict (palette tm) (tm.m l) (writes_sub tm l)

def inputEquiv : (compact tm).Γ (compact tm).k₀ ≃ tm.Γ tm.k₀ where
  toFun := Subtype.val
  invFun x := ⟨x,input_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outputEquiv : (compact tm).Γ (compact tm).k₁ ≃ tm.Γ tm.k₁ where
  toFun := Subtype.val
  invFun x := ⟨x,output_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def forget (c : (compact tm).Cfg) : tm.Cfg := erase (palette tm) c

theorem forget_step (c : (compact tm).Cfg) :
    ((compact tm).step c).map (forget tm) = tm.step (forget tm c) := by
  obtain ⟨_|l,v,s⟩ := c
  · rfl
  · exact congrArg some (restrict_step (palette tm) _ _ v s)

theorem initList_same (t : FinTM2) (xs : List (t.Γ t.k₀)) : (initList t xs).stk t.k₀ = xs := by
  unfold initList
  dsimp only
  rw [dif_pos (rfl : t.k₀=t.k₀)]
  rfl

theorem haltList_same (t : FinTM2) (xs : List (t.Γ t.k₁)) : (haltList t xs).stk t.k₁ = xs := by
  unfold haltList
  dsimp only
  rw [dif_pos (rfl : t.k₁=t.k₁)]
  rfl

theorem forget_init (w : List (tm.Γ tm.k₀)) :
    forget tm (initList (compact tm) (w.map (inputEquiv tm).symm)) = initList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₀
  · subst k
    change (((initList (compact tm) _).stk (compact tm).k₀).map Subtype.val) = (initList tm w).stk tm.k₀
    rw [initList_same,initList_same]
    exact (Equiv.listEquivOfEquiv (inputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,initList,compact,h]

theorem forget_halt (w : List (tm.Γ tm.k₁)) :
    forget tm (haltList (compact tm) (w.map (outputEquiv tm).symm)) = haltList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₁
  · subst k
    change (((haltList (compact tm) _).stk (compact tm).k₁).map Subtype.val) = (haltList tm w).stk tm.k₁
    rw [haltList_same,haltList_same]
    exact (Equiv.listEquivOfEquiv (outputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,haltList,compact,h]

theorem forget_iterate (c : Option (compact tm).Cfg) (n : ℕ) :
    ((flip bind (compact tm).step)^[n] c).map (forget tm) = (flip bind tm.step)^[n] (c.map (forget tm)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases c with
    | none => rfl
    | some c => rw [show (flip bind (compact tm).step) (some c) = (compact tm).step c from rfl,forget_step]; rfl

def compactRun {x : List (tm.Γ tm.k₀)} {y : List (tm.Γ tm.k₁)} {m : ℕ}
    (r : TM2OutputsInTime tm x (some y) m) :
    TM2OutputsInTime (compact tm) (x.map (inputEquiv tm).symm) (some (y.map (outputEquiv tm).symm)) m := by
  refine ⟨⟨r.steps,?_⟩,r.steps_le_m⟩
  let steps := r.steps
  change (flip bind (compact tm).step)^[steps] _ = _
  apply Option.map_injective (erase_injective (palette tm))
  change ((flip bind (compact tm).step)^[steps] _).map (forget tm) = some (forget tm (haltList _ _))
  simp only [forget_iterate,Option.map_some,forget_init,forget_halt]
  exact r.evals_in_steps

end Bundle

/-- Over finite output alphabets, Mathlib machines need no separate working-alphabet assumption. -/
def normalize {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) : TM2ComputableInPolyTime ea eb f := by
  letI : Fintype (m.tm.Γ m.tm.k₁) := Fintype.ofEquiv B m.outputAlphabet.symm
  exact {
    tm := compact m.tm
    inputAlphabet := (inputEquiv m.tm).trans m.inputAlphabet
    outputAlphabet := (outputEquiv m.tm).trans m.outputAlphabet
    time := m.time
    outputsFun := fun a => by
      have r := compactRun m.tm (m.outputsFun a)
      simp only [List.map_map] at r
      exact r }

theorem normalize_finite {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (s : (normalize m).tm.K) : Finite ((normalize m).tm.Γ s) :=
  letterFinite _ _

theorem poly_iff {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} :
    OMA.S_mo_267038.PolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) :=
  ⟨fun ⟨m,_⟩ => ⟨m⟩,fun ⟨m⟩ => ⟨normalize m,normalize_finite m⟩⟩

end
end PathExtension.FiniteAlphabet

namespace PathExtension.Records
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
end PathExtension.Records

namespace PathExtension.Records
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

end PathExtension.Records

namespace PathExtension.Records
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
end PathExtension.Records

namespace PathExtension.Records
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
end PathExtension.Records

namespace PathExtension.Records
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

end PathExtension.Records

namespace PathExtension.Focus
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
end PathExtension.Focus

namespace PathExtension.Focus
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

end PathExtension.Focus

namespace PathExtension.Focus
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

end PathExtension.Focus

namespace PathExtension.Focus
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

end PathExtension.Focus

namespace PathExtension.Focus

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

end PathExtension.Focus

namespace PathExtension.IterMachine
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
end PathExtension.IterMachine

namespace PathExtension.IterMachine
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

end PathExtension.IterMachine

namespace PathExtension.IterMachine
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
end PathExtension.IterMachine

namespace PathExtension.IterMachine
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

end PathExtension.IterMachine

namespace PathExtension.StackGrowth
open Turing TM2 StateTransition

/-- The longest chain of pushes executed by one instruction tree. -/
def pushes {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => pushes q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ | .halt => 0

theorem bounded_update {K : Type} [DecidableEq K] {Γ : K → Type} {n : ℕ}
    {s : ∀ k,List (Γ k)} (hs : ∀ k,(s k).length≤n) (j : K) (w : List (Γ j))
    (hw : w.length≤n) (k : K) : ((Function.update s j w) k).length≤n := by
  by_cases h : k=j
  · subst k; simpa using hw
  · simpa [Function.update_of_ne h] using hs k

theorem aux_bound {K L S : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k,List (Γ k)) (n : ℕ)
    (hs : ∀ k,(s k).length≤n) (j : K) : ((TM2.stepAux q v s).stk j).length≤n+pushes q := by
  induction q generalizing v s n with
  | push k f q ih =>
    have h := ih v (Function.update s k (f v::s k)) (n+1)
      (bounded_update (fun i => (hs i).trans (Nat.le_succ _)) k _ (by simpa using hs k))
    simpa [pushes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  | pop k f q ih =>
    exact ih _ _ n (bounded_update hs k _ (by have hk := hs k; simp [List.length_tail]; omega))
  | peek k f q ih => exact ih _ _ _ hs
  | load f q ih => exact ih _ _ _ hs
  | branch f p q ip iq =>
    cases h : f v with
    | true => simpa [TM2.stepAux,h,pushes] using (ip v s n hs).trans (Nat.add_le_add_left (Nat.le_max_left _ (pushes q)) n)
    | false => simpa [TM2.stepAux,h,pushes] using (iq v s n hs).trans (Nat.add_le_add_left (Nat.le_max_right (pushes p) _) n)
  | halt | goto => simpa [TM2.stepAux,pushes] using hs j

noncomputable def rate (m : FinTM2) : ℕ :=
  letI := m.ΛFin
  Finset.univ.sup (fun l => pushes (m.m l))

theorem step_bound (m : FinTM2) {a b : m.Cfg} (h : m.step a=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m := by
  obtain ⟨l,v,s⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some b at h
    cases h
    let := m.ΛFin
    exact (aux_bound _ _ _ _ hs k).trans (Nat.add_le_add_left (Finset.le_sup (f:=fun i => pushes (m.m i)) (Finset.mem_univ l)) n)

theorem run_bound (m : FinTM2) (steps : ℕ) {a b : m.Cfg}
    (h : (flip Option.bind m.step)^[steps] (some a)=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m*steps := by
  induction steps generalizing b k with
  | zero => cases h; simpa using hs k
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (flip Option.bind m.step)^[s] (some a) with
    | none => rw [he] at h; cases h
    | some c =>
      rw [he] at h
      have grow := step_bound m (a:=c) (b:=b) h _ (fun j => ih he j) k
      simpa [Nat.mul_succ,Nat.add_assoc] using grow

/-- For every run of a given machine the output grows by at most its push rate per transition. -/
theorem output_bound (m : FinTM2) (x : List (Records.A m)) (y : List (Records.B m)) (t : ℕ)
    (h : TM2OutputsInTime m x (some y) t) : y.length≤x.length+rate m*t := by
  have initial (i : m.K) : ((initList m x).stk i).length≤x.length := by
    by_cases eq : i=m.k₀
    · subst i; simp [initList]
    · simp [initList,eq]
  have bound := run_bound m h.steps (a:=initList m x) (b:=haltList m y) h.evals_in_steps x.length initial m.k₁
  simpa [haltList] using bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (rate m) h.steps_le_m) _)

noncomputable def sizePolynomial {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ := Polynomial.X + Polynomial.C (rate M.tm)*M.time

theorem size_bound {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) (d : D) : (eb (f d)).length≤(sizePolynomial M).eval (ea d).length := by
  simpa [sizePolynomial] using output_bound M.tm _ _ _ (M.outputsFun d)

end PathExtension.StackGrowth

namespace PathExtension.Stream

structure Spec (S X Y : Type) where
  initial : S
  action : S → X → List Y × S
  finish : S → List Y

def runFrom {S X Y : Type} (s : Spec S X Y) : S → List X → List Y
  | v,[] => s.finish v
  | v,x::xs => (s.action v x).1 ++ runFrom s (s.action v x).2 xs

def run {S X Y : Type} (s : Spec S X Y) := runFrom s s.initial

open Turing TM2 StateTransition
inductive Tape | input | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.archive,.output},fun k => by cases k <;> decide⟩

variable {S X Y : Type}
abbrev Label (S X Y : Type) := S ⊕ ((S × Option X) ⊕ (Unit ⊕ Option Y))
abbrev Mem (X Y : Type) := Option X × Option Y
abbrev alphabet (X Y : Type) : Tape → Type
  | .input => X
  | .archive | .output => Y

def scan (s : S) : Label S X Y := .inl s
def emit (s : S) (x : Option X) : Label S X Y := .inr (.inl (s,x))
def drain : Label S X Y := .inr (.inr (.inl ()))
def transfer (y : Option Y) : Label S X Y := .inr (.inr (.inr y))

abbrev Cmd (S X Y : Type) := TM2.Stmt (alphabet X Y) (Label S X Y) (Mem X Y)
def jump (l : Label S X Y) : Cmd S X Y := .load (fun _ => (none,none)) (.goto (fun _ => l))
def write : List Y → Cmd S X Y → Cmd S X Y
  | [],q => q
  | y::ys,q => .push .archive (fun _ => y) (write ys q)

def program (f : Spec S X Y) : Label S X Y → Cmd S X Y
  | .inl s => .pop .input (fun _ x => (x,none)) (.goto (fun v => emit s v.1))
  | .inr (.inl (s,none)) => write (f.finish s) (jump drain)
  | .inr (.inl (s,some x)) => write (f.action s x).1 (jump (scan (f.action s x).2))
  | .inr (.inr (.inl ())) => .pop .archive (fun _ y => (none,y)) (.goto (fun v => transfer v.2))
  | .inr (.inr (.inr (some y))) => .push .output (fun _ => y) (jump drain)
  | .inr (.inr (.inr none)) => .load (fun _ => (none,none)) .halt

abbrev machine [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet X Y
  Γk₀Fin := inferInstanceAs (Fintype X)
  Λ := Label S X Y
  main := scan f.initial
  σ := Mem X Y
  initialState := (none,none)
  m := program f

def store (x : List X) (a y : List Y) : ∀ k,List (alphabet X Y k)
  | .input => x
  | .archive => a
  | .output => y

def cfg (l : Option (Label S X Y)) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.Cfg (alphabet X Y) (Label S X Y) (Mem X Y) := ⟨l,v,store x a y⟩

theorem archive_update (x : List X) (a b y : List Y) :
    Function.update (store x a y) .archive b=store x b y := by
  funext k; cases k <;> rfl

theorem written (ys : List Y) (l : Label S X Y) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.stepAux (write ys (jump l)) v (store x a y)=cfg (some l) (none,none) x (ys.reverse++a) y := by
  induction ys generalizing a with
  | nil => rfl
  | cons z zs ih =>
    change TM2.stepAux (write zs (jump l)) v (Function.update (store x a y) .archive (z::a))=_
    rw [archive_update,ih]
    simp

variable [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)
theorem start (xs : List X) : initList (machine f) xs=cfg (some (scan f.initial)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem finished (ys : List Y) : cfg (S:=S) (X:=X) none (none,none) [] [] ys=haltList (machine f) ys := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem read_step (s : S) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (scan s)) (none,none) xs a [])=
      some (cfg (some (emit s xs.head?)) (xs.head?,none) xs.tail a []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem emit_step (s : S) (x : X) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (emit s (some x))) (some x,none) xs a [])=
      some (cfg (some (scan (f.action s x).2)) (none,none) xs ((f.action s x).1.reverse++a) []) :=
  congrArg some (written ..)

theorem end_step (s : S) (a : List Y) :
    (machine f).step (cfg (some (emit s none)) (none,none) [] a [])=
      some (cfg (some drain) (none,none) [] ((f.finish s).reverse++a) []) :=
  congrArg some (written ..)

theorem drain_step (a y : List Y) :
    (machine f).step (cfg (some drain) (none,none) [] a y)=
      some (cfg (some (transfer a.head?)) (none,a.head?) [] a.tail y) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem put_step (z : Y) (a y : List Y) :
    (machine f).step (cfg (some (transfer (some z))) (none,some z) [] a y)=
      some (cfg (some drain) (none,none) [] a (z::y)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem done_step (y : List Y) :
    (machine f).step (cfg (some (transfer none)) (none,none) [] [] y)=
      some (cfg none (none,none) [] [] y) := rfl

end PathExtension.Stream

namespace PathExtension.Stream
open Turing TM2 StateTransition
variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)

def scan_run (s : S) (xs : List X) (a : List Y) :
    EvalsToInTime (machine f).step (cfg (some (scan s)) (none,none) xs a [])
      (some (cfg (some drain) (none,none) [] ((runFrom f s xs).reverse++a) [])) (2*xs.length+2) := by
  induction xs generalizing s a with
  | nil =>
    exact PairMachine.prepend (read_step f s [] a) (PairMachine.oneStep (end_step f s a))
  | cons x xs ih =>
    have tail := ih (f.action s x).2 ((f.action s x).1.reverse++a)
    have steps := PairMachine.prepend (read_step f s (x::xs) a) (PairMachine.prepend (emit_step f s x xs a) tail)
    simpa [FinTM2.Cfg,runFrom,List.reverse_append,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def drain_run (a y : List Y) :
    EvalsToInTime (machine f).step (cfg (some drain) (none,none) [] a y)
      (some (haltList (machine f) (a.reverse++y))) (2*a.length+2) := by
  induction a generalizing y with
  | nil =>
    rw [←finished]
    exact PairMachine.prepend (drain_step f [] y) (PairMachine.oneStep (done_step f y))
  | cons z a ih =>
    have steps := PairMachine.prepend (drain_step f (z::a) y) (PairMachine.prepend (put_step f z a y) (ih (z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def fullRun (xs : List X) : TM2OutputsInTime (machine f) xs (some (run f xs))
    (2*xs.length+2*(run f xs).length+4) := by
  have head := scan_run f f.initial xs []
  have tail := drain_run f (run f xs).reverse []
  simp only [List.append_nil] at head
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at tail
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start]
  have h := EvalsToInTime.trans _ _ _ _ _ _ head tail
  convert h using 1
  omega

def packet (s : S) : Option X → List Y
  | none => f.finish s
  | some x => (f.action s x).1

noncomputable def width : ℕ := Finset.univ.sup (fun (p : S × Option X) => (packet f p.1 p.2).length)

omit [Fintype Y] in
theorem packet_bound (s : S) (x : Option X) : (packet f s x).length≤width f :=
  Finset.le_sup (f:=fun (p : S × Option X) => (packet f p.1 p.2).length) (Finset.mem_univ (s,x))

omit [Fintype Y] in
theorem length_bound (s : S) (xs : List X) : (runFrom f s xs).length≤width f*(xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [runFrom,packet] using packet_bound f s none
  | cons x xs ih =>
    have A := packet_bound f s (some x)
    have B := ih (f.action s x).2
    simpa [runFrom,packet,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add A B

/-- Each input letter and each output letter costs two transitions. The finite rule table
bounds the total output by the largest packet times one more than the input length. -/
noncomputable def compiler : TM2ComputableInPolyTime id id (run f) where
  tm := machine f
  inputAlphabet := Equiv.refl X
  outputAlphabet := Equiv.refl Y
  time := 2*Polynomial.X+2*(Polynomial.C (width f)*(Polynomial.X+1))+4
  outputsFun xs := by
    change TM2OutputsInTime (machine f) (xs.map id) (some ((run f xs).map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun f xs
    refine {r with steps_le_m := r.steps_le_m.trans ?_}
    have h := length_bound f f.initial xs
    change (run f xs).length≤_ at h
    simp
    omega

end PathExtension.Stream

namespace PathExtension.Subroutine
open Turing TM2 StateTransition
variable {K L V : Type} {Γ : K → Type} [DecidableEq K]

/-- A caller designates private stack names, labels, and a control-state field for a callee. -/
structure Link (m : FinTM2) (Γ : K → Type) (L V : Type) where
  key : m.K → K
  symbol : (j : m.K) → m.Γ j ≃ Γ (key j)
  entry : m.Λ → L
  resume : L
  read : V → m.σ
  set : V → m.σ → V

variable {m : FinTM2} (a : Link m Γ L V)

def compile : TM2.Stmt m.Γ m.Λ m.σ → TM2.Stmt Γ L V
  | .push j f q => .push (a.key j) (fun s => a.symbol j (f (a.read s))) (compile q)
  | .peek j f q => .peek (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .pop j f q => .pop (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .load f q => .load (fun s => a.set s (f (a.read s))) (compile q)
  | .branch f p q => .branch (fun s => f (a.read s)) (compile p) (compile q)
  | .goto f => .goto (fun s => a.entry (f (a.read s)))
  | .halt => .goto (fun _ => a.resume)

/-- The inactive stacks and control fields may have arbitrary, fixed contents. -/
structure Frame (a : Link m Γ L V) where
  mem : m.σ → V
  stack : (∀ j,List (m.Γ j)) → ∀ k,List (Γ k)
  read_mem : ∀ v,a.read (mem v)=v
  set_mem : ∀ v w,a.set (mem v) w=mem w
  at_key : ∀ s j,stack s (a.key j)=(s j).map (a.symbol j)
  update : ∀ s j w,Function.update (stack s) (a.key j) (w.map (a.symbol j))=stack (Function.update s j w)

namespace Frame

variable {a} (F : Frame a)

def lift (c : m.Cfg) : TM2.Cfg Γ L V :=
  ⟨some (c.l.elim a.resume a.entry),F.mem c.var,F.stack c.stk⟩

theorem head (s : ∀ j,List (m.Γ j)) (j : m.K) :
    ((F.stack s (a.key j)).head?).map (a.symbol j).symm=(s j).head? := by
  rw [F.at_key]
  cases s j <;> simp

theorem stepAux (q : TM2.Stmt m.Γ m.Λ m.σ) (v : m.σ) (s : ∀ j,List (m.Γ j)) :
    TM2.stepAux (compile a q) (F.mem v) (F.stack s)=F.lift (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    change TM2.stepAux _ _ (Function.update (F.stack s) (a.key k) (_::F.stack s (a.key k)))=_
    simp only [F.read_mem,F.at_key]
    rw [←List.map_cons,F.update]
    exact ih _ _
  | pop k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) (Function.update (F.stack s) (a.key k) (F.stack s (a.key k)).tail)=_
    have t : ((s k).map (a.symbol k)).tail=(s k).tail.map (a.symbol k) := by cases s k <;> rfl
    rw [F.read_mem,F.head,F.set_mem,F.at_key,t,F.update]
    exact ih _ _
  | peek k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) _=_
    rw [F.read_mem,F.head,F.set_mem]
    exact ih _ _
  | load f q ih =>
    change TM2.stepAux _ (a.set _ (f _)) _=_
    rw [F.read_mem,F.set_mem]
    exact ih _ _
  | branch f p q ip iq =>
    cases b : f v <;> simp only [compile,TM2.stepAux,F.read_mem,b,cond_false,cond_true]
    · exact iq _ _
    · exact ip _ _
  | goto f => simp [compile,TM2.stepAux,lift,F.read_mem]
  | halt => rfl

theorem step (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    (c d : m.Cfg) (h : m.step c=some d) : TM2.step prog (F.lift c)=some (F.lift d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some d at h
    cases h
    change some (TM2.stepAux (prog (a.entry l)) (F.mem v) (F.stack s))=_
    rw [hprog]
    exact congrArg some (F.stepAux (m.m l) v s)

def invoke (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    {c d : m.Cfg} {t : ℕ} (h : EvalsToInTime m.step c (some d) t) :
    EvalsToInTime (TM2.step prog) (F.lift c) (some (F.lift d)) t :=
  Records.liftRun F.lift (F.step prog hprog) h

end Frame
end PathExtension.Subroutine

namespace PathExtension.Twin
open Turing TM2 StateTransition
variable (m n : FinTM2) (T L V : Type) (C : T → Type)

abbrev Key := m.K ⊕ (n.K ⊕ T)
abbrev Label := m.Λ ⊕ (n.Λ ⊕ L)
abbrev Mem := m.σ × n.σ × V
abbrev alphabet : Key m n T → Type
  | .inl k => m.Γ k
  | .inr (.inl k) => n.Γ k
  | .inr (.inr k) => C k
abbrev Cmd := TM2.Stmt (alphabet m n T C) (Label m n L) (Mem m n V)

def left (ret : L) : Subroutine.Link m (alphabet m n T C) (Label m n L) (Mem m n V) where
  key := Sum.inl
  symbol k := Equiv.refl (m.Γ k)
  entry := Sum.inl
  resume := .inr (.inr ret)
  read := Prod.fst
  set s w := (w,s.2)

def right (ret : L) : Subroutine.Link n (alphabet m n T C) (Label m n L) (Mem m n V) where
  key k := .inr (.inl k)
  symbol k := Equiv.refl (n.Γ k)
  entry k := .inr (.inl k)
  resume := .inr (.inr ret)
  read s := s.2.1
  set s w := (s.1,w,s.2.2)

def store (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    ∀ k,List (alphabet m n T C k)
  | .inl k => x k
  | .inr (.inl k) => y k
  | .inr (.inr t) => z t

variable [DecidableEq T]

theorem updateL (x y z) (k : m.K) (w : List (m.Γ k)) :
    Function.update (store m n T C x y z) (.inl k) w=store m n T C (Function.update x k w) y z := by
  funext i; rcases i with j|j
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj e)),store]
  · cases j <;> rfl

theorem updateR (x y z) (k : n.K) (w : List (n.Γ k)) :
    Function.update (store m n T C x y z) (.inr (.inl k)) w=store m n T C x (Function.update y k w) z := by
  funext i; rcases i with j|(j|t)
  · rfl
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))),store]
  · rfl

theorem updateT (x y z) (k : T) (w : List (C k)) :
    Function.update (store m n T C x y z) (.inr (.inr k)) w=store m n T C x y (Function.update z k w) := by
  funext i; rcases i with j|(j|t)
  · rfl
  · rfl
  · by_cases h : t=k
    · subst t; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inr.inj (Sum.inr.inj e))),store]

def leftFrame (ret : L) (nv : n.σ) (v : V) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (left m n T L V C ret) where
  mem s := (s,nv,v)
  stack x := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C s y z) (.inl j) (w.map id)=_
    rw [List.map_id]; exact updateL m n T C s y z j w

def rightFrame (ret : L) (mv : m.σ) (v : V) (x : ∀ k,List (m.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (right m n T L V C ret) where
  mem s := (mv,s,v)
  stack y := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C x s z) (.inr (.inl j)) (w.map id)=_
    rw [List.map_id]; exact updateR m n T C x s z j w

def program (retL retR : L) (outer : L → Cmd m n T L V C) : Label m n L → Cmd m n T L V C
  | .inl l => Subroutine.compile (left m n T L V C retL) (m.m l)
  | .inr (.inl r) => Subroutine.compile (right m n T L V C retR) (n.m r)
  | .inr (.inr t) => outer t

end PathExtension.Twin

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

abbrev Phase := (Bool ⊕ (Bool × Option (B m))) ⊕ Unit
abbrev Work := Option (B m)
abbrev Token (_ : Unit) := B m
abbrev Key := Twin.Key m n Unit
abbrev Label := Twin.Label m n (Phase m)
abbrev Mem := Twin.Mem m n (Work m)
abbrev Cmd := Twin.Cmd m n Unit (Phase m) (Work m) (Token m)

def take (second : Bool) : Phase m := .inl (.inl second)
def carry (second : Bool) (b : Option (B m)) : Phase m := .inl (.inr (second,b))
def stop : Phase m := .inr ()
def outerLabel (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none)) (.goto (fun _ => l))

def outer (wire : B m ≃ A n) : Phase m → Cmd m n
  | .inl (.inl false) => .pop (.inl m.k₁) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m false s.2.2)))
  | .inl (.inl true) => .pop (.inr (.inr ())) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m true s.2.2)))
  | .inl (.inr (false,some b)) => .push (.inr (.inr ())) (fun _ => b) (jump m n (outerLabel m n (take m false)))
  | .inl (.inr (true,some b)) => .push (.inr (.inl n.k₀)) (fun _ => wire b) (jump m n (outerLabel m n (take m true)))
  | .inl (.inr (false,none)) => jump m n (outerLabel m n (take m true))
  | .inl (.inr (true,none)) => jump m n (.inr (.inl n.main))
  | .inr () => .halt

def program (wire : B m ≃ A n) :=
  Twin.program m n Unit (Phase m) (Work m) (Token m) (take m false) (stop m) (outer m n wire)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
variable [Fintype (B m)]

abbrev machine (wire : B m ≃ A n) : FinTM2 where
  K := Key m n
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Unit (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := .inl m.main
  σ := Mem m n
  initialState := (m.initialState,n.initialState,none)
  m := program m n wire

def leftFrame := Twin.leftFrame m n Unit (Phase m) (Work m) (Token m) (take m false)
  n.initialState none (emptyInner n) (fun _ => [])
def rightFrame := Twin.rightFrame m n Unit (Phase m) (Work m) (Token m) (stop m)
  m.initialState none (emptyInner m) (fun _ => [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (b : List (B m)) :
    TM2.Cfg (Twin.alphabet m n Unit (Token m)) (Label m n) (Mem m n) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Unit (Token m) x y (fun _ => b)⟩

def middle (p : Phase m) (v : Work m) (x b : List (B m)) (y : List (A n)) :=
  state m n (some (outerLabel m n p)) v (onlyStack m m.k₁ x) (onlyStack n n.k₀ y) b

variable (wire : B m ≃ A n)
theorem start (xs : List (A m)) : initList (machine m n wire) xs=(leftFrame m n).lift (initList m xs) := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store]
    · simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store,h]
  · rfl
  · rfl

omit [Fintype (B m)] in
theorem after_left (w : List (B m)) : (leftFrame m n).lift (haltList m w)=middle m n (take m false) none w [] [] := by
  unfold middle
  rw [only_empty,←halt_store]
  rfl

omit [Fintype (B m)] in
theorem before_right (w : List (A n)) : state m n (some (.inr (.inl n.main))) none (emptyInner m)
    (onlyStack n n.k₀ w) []=(rightFrame m n).lift (initList n w) := by
  rw [←init_store]
  rfl

theorem after_right (w : List (B n)) :
    (machine m n wire).step ((rightFrame m n).lift (haltList n w))=some (haltList (machine m n wire) w) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right]
    · simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right,h]
  · rfl

end PathExtension.Pipeline

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

theorem read_left (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m false) none x b y)=
    some (middle m n (carry m false x.head?) x.head? x.tail b y) := by
  apply congrArg some
  change (⟨_,_,_⟩ : (machine m n wire).Cfg)=_
  apply PathExtension.Frame.cfg_ext
  · change some (outerLabel m n (carry m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_left (z : B m) (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false (some z)) (some z) x b y)=
    some (middle m n (take m false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem finish_left (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false none) none [] b y)=
    some (middle m n (take m true) none [] b y) := rfl

theorem read_buffer (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m true) none [] b y)=
    some (middle m n (carry m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem put_right (z : B m) (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true (some z)) (some z) [] b y)=
    some (middle m n (take m true) none [] b (wire z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inr (.inl n.k₀)) (wire z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem begin_right (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true none) none [] [] y)=
    some ((rightFrame m n).lift (initList n y)) := by
  rw [←before_right]
  unfold middle
  rw [only_empty]
  rfl

def rewind (x b : List (B m)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m false) none x b [])
      (some (middle m n (take m true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_left m n wire [] b []) (PairMachine.oneStep (finish_left m n wire b []))
  | cons z x ih =>
    have t := PairMachine.prepend (read_left m n wire (z::x) b [])
      (PairMachine.prepend (stash_left m n wire z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

def reload (b : List (B m)) (y : List (A n)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m true) none [] b y)
      (some ((rightFrame m n).lift (initList n (b.reverse.map wire++y)))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_buffer m n wire [] y) (PairMachine.oneStep (begin_right m n wire y))
  | cons z b ih =>
    have t := PairMachine.prepend (read_buffer m n wire (z::b) y)
      (PairMachine.prepend (put_right m n wire z b y) (ih (wire z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

end PathExtension.Pipeline

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (y.map wire) (some z) u) :
    TM2OutputsInTime (machine m n wire) x (some z) (t+4*y.length+u+5) := by
  let M := machine m n wire
  have one := (leftFrame m n).invoke (program m n wire) (fun _ => rfl) first
  change EvalsToInTime M.step ((leftFrame m n).lift (initList m x)) (some ((leftFrame m n).lift (haltList m y))) t at one
  rw [←start m n wire,after_left] at one
  have two := rewind m n wire y []
  have three := reload m n wire y.reverse []
  simp only [List.append_nil] at two
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at three
  have four := (rightFrame m n).invoke (program m n wire) (fun _ => rfl) second
  change EvalsToInTime M.step _ _ u at four
  have five := PairMachine.oneStep (after_right m n wire z)
  have a := EvalsToInTime.trans M.step _ _ _ _ _ one two
  have b := EvalsToInTime.trans M.step _ _ _ _ _ a three
  have c := EvalsToInTime.trans M.step _ _ _ _ _ b four
  have d := EvalsToInTime.trans M.step _ _ _ _ _ c five
  change EvalsToInTime M.step _ (some (haltList M z)) _
  have clock : t+4*y.length+u+5=1+(u+(2*y.length+2+(2*y.length+2+t))) := by omega
  rw [clock]
  exact d

/-- Polynomial-time composition for arbitrary input and output representations. Each callee
has private stacks. Two transfers relay the intermediate word without assuming it is nonempty. -/
noncomputable def compose {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (P : TM2ComputableInPolyTime ea eb f) (Q : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let wire := P.outputAlphabet.trans Q.inputAlphabet.symm
  let := Q.tm.Γk₀Fin
  letI : Fintype (B P.tm) := Fintype.ofEquiv (A Q.tm) wire.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm wire,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := P.time+4*size+Q.time.comp size+5, outputsFun := ?_}
  intro d
  let mid := (eb (f d)).map P.outputAlphabet.invFun
  have relay : mid.map wire=(eb (f d)).map Q.inputAlphabet.invFun := by
    simp [mid,wire,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  have second := Q.outputsFun (f d)
  rw [←relay] at second
  let run := fullRun P.tm Q.tm wire _ mid _ _ _ (P.outputsFun d) second
  refine {run with steps_le_m := run.steps_le_m.trans ?_}
  have len := StackGrowth.size_bound P d
  change (eb (f d)).length ≤ size.eval (ea d).length at len
  have limit := natEvalMono Q.time len
  simp [mid,Polynomial.eval_comp]
  omega

end PathExtension.Pipeline

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

/-- Two buffers independently store reversed input and reversed left output. -/
abbrev Token : Bool → Type
  | false => A m
  | true => B m
abbrev Phase := (Bool × Bool) ⊕ ((Bool × Option (A m)) ⊕ ((Bool × Option (B m)) ⊕ Unit))
abbrev Work := Option (A m) × Option (B m)
abbrev Label := Twin.Label m n (Phase m)
abbrev Cmd := Twin.Cmd m n Bool (Phase m) (Work m) (Token m)
def take (output buffer : Bool) : Phase m := .inl (output,buffer)
def cin (buffer : Bool) (x : Option (A m)) : Phase m := .inr (.inl (buffer,x))
def cout (buffer : Bool) (x : Option (B m)) : Phase m := .inr (.inr (.inl (buffer,x)))
def switch : Phase m := .inr (.inr (.inr ()))
def label (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none,none)) (.goto (fun _ => l))

def outer (input : A m ≃ A n) (output : B m ≃ B n) : Phase m → Cmd m n
  | .inl (false,false) => .pop (.inl m.k₀) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m false s.2.2.1)))
  | .inl (false,true) => .pop (.inr (.inr false)) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m true s.2.2.1)))
  | .inl (true,false) => .pop (.inl m.k₁) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m false s.2.2.2)))
  | .inl (true,true) => .pop (.inr (.inr true)) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m true s.2.2.2)))
  | .inr (.inl (false,some x)) => .push (.inr (.inr false)) (fun _ => x) (jump m n (label m n (take m false false)))
  | .inr (.inl (false,none)) => jump m n (label m n (take m false true))
  | .inr (.inl (true,some x)) => .push (.inl m.k₀) (fun _ => x)
      (.push (.inr (.inl n.k₀)) (fun _ => input x) (jump m n (label m n (take m false true))))
  | .inr (.inl (true,none)) => jump m n (.inl m.main)
  | .inr (.inr (.inl (false,some y))) => .push (.inr (.inr true)) (fun _ => y) (jump m n (label m n (take m true false)))
  | .inr (.inr (.inl (false,none))) => jump m n (label m n (take m true true))
  | .inr (.inr (.inl (true,some y))) => .push (.inr (.inl n.k₁)) (fun _ => output y) (jump m n (label m n (take m true true)))
  | .inr (.inr (.inl (true,none))) => .halt
  | .inr (.inr (.inr ())) => jump m n (.inr (.inl n.main))

def program (input : A m ≃ A n) (output : B m ≃ B n) :=
  Twin.program m n Bool (Phase m) (Work m) (Token m) (switch m) (take m true false) (outer m n input output)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
local instance : Fintype (A m) := m.Γk₀Fin
variable [Fintype (B m)]

abbrev machine (input : A m ≃ A n) (output : B m ≃ B n) : FinTM2 where
  K := Twin.Key m n Bool
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Bool (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := label m n (take m false false)
  σ := Twin.Mem m n (Work m)
  initialState := (m.initialState,n.initialState,none,none)
  m := program m n input output

def buffers (x : List (A m)) (y : List (B m)) : ∀ k,List (Token m k)
  | false => x
  | true => y

def leftFrame (w : List (A n)) := Twin.leftFrame m n Bool (Phase m) (Work m) (Token m) (switch m)
  n.initialState (none,none) (onlyStack n n.k₀ w) (buffers m [] [])
def rightFrame (w : List (B m)) := Twin.rightFrame m n Bool (Phase m) (Work m) (Token m) (take m true false)
  m.initialState (none,none) (onlyStack m m.k₁ w) (buffers m [] [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k))
    (a : List (A m)) (b : List (B m)) : TM2.Cfg (Twin.alphabet m n Bool (Token m)) (Label m n) (Twin.Mem m n (Work m)) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Bool (Token m) x y (buffers m a b)⟩

def inputCfg (p : Phase m) (v : Option (A m)) (x y : List (A m)) (z : List (A n)) :=
  state m n (some (label m n p)) (v,none) (onlyStack m m.k₀ x) (onlyStack n n.k₀ z) y []
def outputCfg (p : Phase m) (v : Option (B m)) (x y : List (B m)) (z : List (B n)) :=
  state m n (some (label m n p)) (none,v) (onlyStack m m.k₁ x) (onlyStack n n.k₁ z) [] y

variable (input : A m ≃ A n) (output : B m ≃ B n)
theorem start (xs : List (A m)) : initList (machine m n input output) xs=inputCfg m n (take m false false) none xs [] [] := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,inputCfg,state,Twin.store,only_at]
    · simp [initList,inputCfg,state,Twin.store,onlyStack,emptyInner,h]
  · simp [inputCfg,state,Twin.store,only_empty,emptyInner,initList]
  · cases t <;> rfl

theorem call_right (w : List (B m)) (z : List (A n)) :
    (machine m n input output).step ((leftFrame m n z).lift (haltList m w))=
      some ((rightFrame m n w).lift (initList n z)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change (haltList m w).stk k=onlyStack m m.k₁ w k
    rw [halt_store]
  · change onlyStack n n.k₀ z j=(initList n z).stk j
    rw [init_store]
  · rfl

omit [Fintype (B m)] in
theorem return_right (w : List (B m)) (z : List (B n)) :
    (rightFrame m n w).lift (haltList n z)=outputCfg m n (take m true false) none w [] z := by
  unfold outputCfg
  rw [←halt_store n z]
  rfl

end PathExtension.Fork

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

theorem read_input (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false false) none x b y)=
    some (inputCfg m n (cin m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cin m false ((onlyStack m m.k₀ x) m.k₀).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₀ x) m.k₀).head?,none)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₀) (((onlyStack m m.k₀ x) m.k₀).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_input (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m false (some z)) (some z) x b y)=
    some (inputCfg m n (take m false false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_input (b : List (A m)) :
    (machine m n input output).step (inputCfg m n (cin m false none) none [] b [])=
    some (inputCfg m n (take m false true) none [] b []) := rfl

theorem read_dup (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false true) none x b y)=
    some (inputCfg m n (cin m true b.head?) b.head? x b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem duplicate (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true (some z)) (some z) x b y)=
    some (inputCfg m n (take m false true) none (z::x) b (input z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  let s := Twin.store m n Bool (Token m) (onlyStack m m.k₀ x) (onlyStack n n.k₀ y) (buffers m b [])
  let t := Function.update s (.inl m.k₀) (z::(onlyStack m m.k₀ x) m.k₀)
  change Function.update t (.inr (.inl n.k₀)) (input z::t (.inr (.inl n.k₀))) k=_
  unfold t s
  rw [only_at,Twin.updateL]
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₀)) (input z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem,Function.update_idem]
  rfl

theorem begin_left (x : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true none) none x [] y)=
    some ((leftFrame m n y).lift (initList m x)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  change onlyStack m m.k₀ x k=(initList m x).stk k
  rw [init_store]

theorem read_output (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true false) none x b y)=
    some (outputCfg m n (cout m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cout m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,none,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_output (z : B m) (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false (some z)) (some z) x b y)=
    some (outputCfg m n (take m true false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_output (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false none) none [] b y)=
    some (outputCfg m n (take m true true) none [] b y) := rfl

theorem read_join (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true true) none [] b y)=
    some (outputCfg m n (cout m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem prepend_output (z : B m) (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true (some z)) (some z) [] b y)=
    some (outputCfg m n (take m true true) none [] b (output z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₁)) (output z::(onlyStack n n.k₁ y) n.k₁) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem finished (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true none) none [] [] y)=some (haltList (machine m n input output) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change onlyStack m m.k₁ [] k=[]
    rw [only_empty]; rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,only_at,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
    · simp [haltList,h,onlyStack,emptyInner,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
  · cases t <;> rfl

end PathExtension.Fork

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

def rewind_input (x b : List (A m)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false false) none x b [])
    (some (inputCfg m n (take m false true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_input m n input output [] b []) (PairMachine.oneStep (flip_input m n input output b))
  | cons z x ih =>
    have r := PairMachine.prepend (read_input m n input output (z::x) b [])
      (PairMachine.prepend (stash_input m n input output z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def copy_input (b x : List (A m)) (y : List (A n)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false true) none x b y)
    (some ((leftFrame m n (b.reverse.map input++y)).lift (initList m (b.reverse++x)))) (2*b.length+2) := by
  induction b generalizing x y with
  | nil => exact PairMachine.prepend (read_dup m n input output x [] y) (PairMachine.oneStep (begin_left m n input output x y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_dup m n input output x (z::b) y)
      (PairMachine.prepend (duplicate m n input output z x b y) (ih (z::x) (input z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def rewind_output (x b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true false) none x b y)
    (some (outputCfg m n (take m true true) none [] (x.reverse++b) y)) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_output m n input output [] b y) (PairMachine.oneStep (flip_output m n input output b y))
  | cons z x ih =>
    have r := PairMachine.prepend (read_output m n input output (z::x) b y)
      (PairMachine.prepend (stash_output m n input output z x b y) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def join_output (b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true true) none [] b y)
    (some (haltList (machine m n input output) (b.reverse.map output++y))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_join m n input output [] y) (PairMachine.oneStep (finished m n input output y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_join m n input output (z::b) y)
      (PairMachine.prepend (prepend_output m n input output z b y) (ih (output z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (x.map input) (some z) u) :
    TM2OutputsInTime (machine m n input output) x (some (y.map output++z)) (4*x.length+t+u+4*y.length+9) := by
  let M := machine m n input output
  have a := rewind_input m n input output x []
  have b := copy_input m n input output x.reverse [] []
  have c := (leftFrame m n (x.map input)).invoke (program m n input output) (fun _ => rfl) first
  have d := PairMachine.oneStep (call_right m n input output y (x.map input))
  have e := (rightFrame m n y).invoke (program m n input output) (fun _ => rfl) second
  have f := rewind_output m n input output y [] z
  have g := join_output m n input output y.reverse z
  simp only [List.append_nil] at a f
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at b g
  rw [←start m n input output] at a
  rw [←return_right] at f
  have ab := EvalsToInTime.trans M.step _ _ _ _ _ a b
  have abc := EvalsToInTime.trans M.step _ _ _ _ _ ab c
  have abcd := EvalsToInTime.trans M.step _ _ _ _ _ abc d
  have abcde := EvalsToInTime.trans M.step _ _ _ _ _ abcd e
  have abcdef := EvalsToInTime.trans M.step _ _ _ _ _ abcde f
  have allSteps := EvalsToInTime.trans M.step _ _ _ _ _ abcdef g
  have clock : 4*x.length+t+u+4*y.length+9=
      (2*y.length+2)+((2*y.length+2)+(u+(1+(t+((2*x.length+2)+(2*x.length+2)))))) := by omega
  change EvalsToInTime M.step _ (some (haltList M _)) _
  rw [clock]
  exact allSteps

/-- Duplicate the input, run two polynomial-time machines, and concatenate their outputs. -/
noncomputable def append {D X Y : Type} [Fintype Y] {ea : D → List X} {f g : D → List Y}
    (P : TM2ComputableInPolyTime ea id f) (Q : TM2ComputableInPolyTime ea id g) :
    TM2ComputableInPolyTime ea id (fun d => f d++g d) := by
  let input := P.inputAlphabet.trans Q.inputAlphabet.symm
  let output := P.outputAlphabet.trans Q.outputAlphabet.symm
  letI : Fintype (B P.tm) := Fintype.ofEquiv Y P.outputAlphabet.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm input output,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := 4*Polynomial.X+P.time+Q.time+4*size+9, outputsFun := ?_}
  intro d
  let x := (ea d).map P.inputAlphabet.invFun
  let y := (f d).map P.outputAlphabet.invFun
  have hin : x.map input=(ea d).map Q.inputAlphabet.invFun := by
    simp [x,input,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have hout : y.map output=(f d).map Q.outputAlphabet.invFun := by
    simp [y,output,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have second := Q.outputsFun d
  rw [←hin] at second
  have r := fullRun P.tm Q.tm input output x y _ _ _ (P.outputsFun d) second
  rw [hout,←List.map_append] at r
  refine {r with steps_le_m := r.steps_le_m.trans ?_}
  have h := StackGrowth.size_bound P d
  change (f d).length ≤ size.eval (ea d).length at h
  simp [x,y]
  omega

end PathExtension.Fork

namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type)
inductive Tape | input | buffer | front | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.buffer,.front,.output},fun t => by cases t <;> decide⟩
abbrev alphabet : Tape → Type
  | .input => Option Y
  | .buffer | .front => Y
  | .output => Bool
abbrev Label := (Bool ⊕ Option (Option Y)) ⊕ (Option Y ⊕ (Bool ⊕ Bool))
abbrev Mem := Option (Option Y) × Option Y
abbrev Cmd := TM2.Stmt (alphabet Y) (Label Y) (Mem Y)

def scan : Label Y := .inl (.inl false)
def reverseLeft : Label Y := .inl (.inl true)
def save (x : Option (Option Y)) : Label Y := .inl (.inr x)
def move (x : Option Y) : Label Y := .inr (.inl x)
def compare (ok : Bool) : Label Y := .inr (.inr (.inl ok))
def cleanup (ok : Bool) : Label Y := .inr (.inr (.inr ok))
def jump (l : Label Y) : Cmd Y := .load (fun _ => (none,none)) (.goto (fun _ => l))

def program [DecidableEq Y] : Label Y → Cmd Y
  | .inl (.inl false) => .pop .input (fun _ x => (x,none)) (.goto (fun s => save Y s.1))
  | .inl (.inr (some (some x))) => .push .buffer (fun _ => x) (jump Y (scan Y))
  | .inl (.inr _) => jump Y (reverseLeft Y)
  | .inl (.inl true) => .pop .buffer (fun _ x => (none,x)) (.goto (fun s => move Y s.2))
  | .inr (.inl (some x)) => .push .front (fun _ => x) (jump Y (reverseLeft Y))
  | .inr (.inl none) => jump Y (compare Y true)
  | .inr (.inr (.inl ok)) =>
    .pop .input (fun _ x => (x,none)) (.pop .front (fun s y => (s.1,y))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => ok && decide (s.1.join=s.2)) (jump Y (compare Y true)) (jump Y (compare Y false)))
        (.branch (fun s => ok && s.2.isNone) (jump Y (cleanup Y true)) (jump Y (cleanup Y false)))))
  | .inr (.inr (.inr ok)) =>
    .pop .front (fun _ y => (none,y)) (.branch (fun s => s.2.isSome)
      (jump Y (cleanup Y false))
      (.push .output (fun _ => ok) (.load (fun _ => (none,none)) .halt)))

abbrev machine [Fintype Y] [DecidableEq Y] : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet Y
  Γk₀Fin := inferInstanceAs (Fintype (Option Y))
  Λ := Label Y
  main := scan Y
  σ := Mem Y
  initialState := (none,none)
  m := program Y

def cfg (l : Option (Label Y)) (v : Mem Y) (x : List (Option Y)) (b a : List Y) (o : List Bool := []) :
    TM2.Cfg (alphabet Y) (Label Y) (Mem Y) :=
  ⟨l,v,fun k => match k with | .input => x | .buffer => b | .front => a | .output => o⟩

def encoding (p : List Y × List Y) := p.1.map some ++ none :: p.2.map some

variable [Fintype Y] [DecidableEq Y]
theorem start (xs : List (Option Y)) : initList (machine Y) xs=cfg Y (some (scan Y)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem readLeft (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (scan Y)) (none,none) x b [])=some (cfg Y (some (save Y x.head?)) (x.head?,none) x.tail b []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem saveLeft (y : Y) (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some (some y)))) (some (some y),none) x b [])=
      some (cfg Y (some (scan Y)) (none,none) x (y::b) []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem separator (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some none))) (some none,none) x b [])=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b []) := rfl

theorem readBuffer (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)=
      some (cfg Y (some (move Y b.head?)) (none,b.head?) x b.tail a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem restore (y : Y) (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (move Y (some y))) (none,some y) x b a)=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b (y::a)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem beginTest (x : List (Option Y)) (a : List Y) :
    (machine Y).step (cfg Y (some (move Y none)) (none,none) x [] a)=
      some (cfg Y (some (compare Y true)) (none,none) x [] a) := rfl

theorem equalStep (y : Y) (ok : Bool) (x a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (some y::x.map some) [] a)=
      some (cfg Y (some (compare Y (ok && decide (some y=a.head?)))) (none,none) (x.map some) [] a.tail) := by
  cases h : ok && decide (some y=a.head?) <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,jump,h]
  all_goals intro k; cases k <;> rfl

theorem endTest (ok : Bool) (a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) [] [] a)=
      some (cfg Y (some (cleanup Y (ok && a.head?.isNone))) (none,none) [] [] a.tail) := by
  cases h : ok && a.head?.isNone <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,cleanup,jump,h]
  all_goals intro k; cases k <;> rfl

theorem discard (z : Y) (a : List Y) (ok : Bool) :
    (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] (z::a))=
      some (cfg Y (some (cleanup Y false)) (none,none) [] [] a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem accept (ok : Bool) : (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] [])=
    some (haltList (machine Y) [ok]) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

end PathExtension.CompareWords

namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type) [Fintype Y] [DecidableEq Y]

def scanRun (xs : List Y) (tail : List (Option Y)) (b : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (scan Y)) (none,none) (xs.map some++none::tail) b [])
      (some (cfg Y (some (reverseLeft Y)) (none,none) tail (xs.reverse++b) [])) (2*xs.length+2) := by
  induction xs generalizing b with
  | nil => exact PairMachine.prepend (readLeft Y (none::tail) b) (PairMachine.oneStep (separator Y tail b))
  | cons z xs ih =>
    have r := PairMachine.prepend (readLeft Y (some z::(xs.map some++none::tail)) b)
      (PairMachine.prepend (saveLeft Y z _ b) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def flipRun (b : List Y) (x : List (Option Y)) (a : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)
      (some (cfg Y (some (compare Y true)) (none,none) x [] (b.reverse++a))) (2*b.length+2) := by
  induction b generalizing a with
  | nil => exact PairMachine.prepend (readBuffer Y x [] a) (PairMachine.oneStep (beginTest Y x a))
  | cons z b ih =>
    have r := PairMachine.prepend (readBuffer Y x (z::b) a)
      (PairMachine.prepend (restore Y z x b a) (ih (z::a)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def cleanRun (a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] a)
      (some (haltList (machine Y) [ok && a.isEmpty])) (a.length+1) := by
  induction a generalizing ok with
  | nil => simpa [FinTM2.Cfg] using PairMachine.oneStep (accept Y ok)
  | cons z a ih => simpa [FinTM2.Cfg] using PairMachine.prepend (discard Y z a ok) (ih false)

def testRun (xs a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (xs.map some) [] a)
      (some (haltList (machine Y) [ok && decide (xs=a)])) (xs.length+a.length+2) := by
  induction xs generalizing a ok with
  | nil =>
    have r := PairMachine.prepend (endTest Y ok a) (cleanRun Y a.tail (ok && a.head?.isNone))
    have e : (ok && a.head?.isNone && a.tail.isEmpty)=(ok && decide ([] = a)) := by cases a <;> simp
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail])}
  | cons x xs ih =>
    let flag := ok && decide (some x=a.head?)
    have r := PairMachine.prepend (equalStep Y x ok xs a) (ih a.tail flag)
    have e : (flag && decide (xs=a.tail))=(ok && decide (x::xs=a)) := by
      cases a with
      | nil => simp [flag]
      | cons y a => simp [flag,Bool.and_assoc]; rfl
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail]; omega)}

def fullRun (a b : List Y) : TM2OutputsInTime (machine Y) (encoding Y (a,b)) (some [decide (a=b)]) (5*a.length+b.length+6) := by
  have x := scanRun Y a (b.map some) []
  have y := flipRun Y a.reverse (b.map some) []
  have z := testRun Y b a true
  simp only [List.append_nil] at x
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at y
  simp only [Bool.true_and] at z
  have ab := EvalsToInTime.trans (machine Y).step _ _ _ _ _ x y
  have r := EvalsToInTime.trans (machine Y).step _ _ _ _ _ ab z
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start,encoding]
  have eq : decide (a=b)=decide (b=a) := by by_cases h : a=b <;> simp_all [eq_comm]
  rw [eq]
  exact {r with steps_le_m := r.steps_le_m.trans (by omega)}

noncomputable def compiler : TM2ComputableInPolyTime (encoding Y) (fun b : Bool => [b]) (fun p => decide (p.1=p.2)) where
  tm := machine Y
  inputAlphabet := Equiv.refl (Option Y)
  outputAlphabet := Equiv.refl Bool
  time := 5*Polynomial.X+1
  outputsFun p := by
    obtain ⟨a,b⟩ := p
    change TM2OutputsInTime (machine Y) ((encoding Y (a,b)).map id) (some ([decide (a=b)].map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun Y a b
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encoding]; omega)}

end PathExtension.CompareWords

namespace PathExtension.Interop
open Turing
def reindex {α β δ A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (u : δ → α) (m : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (ea ∘ u) eb (f ∘ u) :=
  { m with outputsFun := fun z => m.outputsFun (u z) }
end PathExtension.Interop
namespace PathExtension.WordProgram
open Turing
noncomputable def uniform {D X Y : Type} {e : D → List X} {f g : D → List Y}
    (M : TM2ComputableInPolyTime e id f) (eq : ∀ d,f d=g d) : TM2ComputableInPolyTime e id g := by
  have same := funext eq
  exact same ▸ M

theorem composition {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (M : TM2ComputableInPolyTime ea eb f) (N : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := ⟨Pipeline.compose M N⟩
noncomputable def thenWord {D X Y Z : Type} {e : D → List X} {f : D → List Y} {g : List Y → List Z}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime e id (g ∘ f) :=
  Classical.choice (WordProgram.composition M N)

/-- A symbolwise substitution with fixed initial and final alphabets. -/
def substSpec {X Y : Type} (f : X → List Y) : Stream.Spec Unit X Y where
  initial := ()
  action _ s := (f s,())
  finish _ := []

theorem subst_run {X Y : Type} (f : X → List Y) (xs : List X) :
    Stream.runFrom (substSpec f) () xs=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x ++ ·) ih

noncomputable def substitute {X Y : Type} [Fintype X] [Fintype Y] (f : X → List Y) :
    TM2ComputableInPolyTime id id (List.flatMap f) :=
  uniform (Stream.compiler (substSpec f)) (subst_run f)
end PathExtension.WordProgram

namespace PathExtension.Records
open Turing
noncomputable def mapPolynomial {D E X Y : Type} [Inhabited X] [Fintype Y]
    {ea : D → List X} {eb : E → List Y} {f : D → E} (M : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (framed ea) (framed eb) (List.map f) := by
  exact mapMachine M (StackGrowth.sizePolynomial M) (StackGrowth.size_bound M)
end PathExtension.Records

namespace PathExtension.WordOps
open Turing
open WordProgram (uniform thenWord substitute)
noncomputable def append {D X Ω : Type} [Fintype X] [Fintype Ω] {e : D → List X} {f g : D → List Ω}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun d => f d++g d) := by
  exact Fork.append M N

/-- Drop outer record boundaries after a batch produces word-valued results. -/
def flattenSpec (Y : Type) : Stream.Spec Unit (Option Y) Y where
  initial := ()
  action _ s := (s.toList,())
  finish _ := []

theorem flatten_run {Y : Type} (xs : List (Option Y)) :
    Stream.runFrom (flattenSpec Y) () xs=xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s with
    | none => exact ih
    | some s => exact congrArg (s::·) ih

theorem unpack_records {D Y : Type} (e : D → List Y) (ds : List D) :
    (Records.framed e ds).filterMap id=ds.flatMap e := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.filterMap_append]
    change ((e d).map some).filterMap id ++ (Records.framed e ds).filterMap id = _
    rw [ih]
    simp

noncomputable def batch {D X Y : Type} [Inhabited X] [Fintype Y] {e : D → List X} {f : D → List Y}
    (M : TM2ComputableInPolyTime e id f) : TM2ComputableInPolyTime (Records.framed e) id (List.flatMap f) := by
  let mapped := Records.mapPolynomial M
  let flat := Interop.reindex (Records.framed (id : List Y → List Y)) (Stream.compiler (flattenSpec Y))
  let both := Classical.choice (WordProgram.composition mapped flat)
  apply uniform both
  intro ds
  change Stream.runFrom (flattenSpec Y) () (Records.framed id (ds.map f))=_
  rw [flatten_run,unpack_records]
  rw [List.flatMap_id,List.flatMap_def (l:=ds)]
end PathExtension.WordOps

namespace PathExtension.WordOps
open Turing
open WordProgram (uniform thenWord substitute)

def constSpec (X : Type) {Y : Type} (out : List Y) : Stream.Spec Unit X Y where
  initial := ()
  action _ _ := ([],())
  finish _ := out

theorem const_eval {X Y : Type} (out : List Y) (xs : List X) :
    Stream.runFrom (constSpec X out) () xs=out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def constant {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (out : List Y) :
    TM2ComputableInPolyTime e id (fun _ => out) :=
  uniform (Interop.reindex e (Stream.compiler (constSpec X out))) (fun d => const_eval _ (e d))

noncomputable def mapLetters {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) :
    TM2ComputableInPolyTime id id (List.map f) :=
  uniform (substitute (fun x => [f x])) (fun xs => by induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (f x::·) ih)

abbrev Test {D X : Type} (e : D → List X) (p : D → Bool) :=
  TM2ComputableInPolyTime e id (fun d => [p d])

def gateSpec (Y : Type) : Stream.Spec Bool (Bool ⊕ Y) Y where
  initial := false
  action b s := match s with
    | .inl c => ([],c)
    | .inr y => (if b then [y] else [],b)
  finish _ := []

theorem gate_payload {Y : Type} (b : Bool) (xs : List Y) :
    Stream.runFrom (gateSpec Y) b (xs.map Sum.inr) = if b then xs else [] := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b with
    | false => exact ih
    | true => exact congrArg (x::·) ih

/-- Emit an arbitrary word-valued result precisely when the Boolean test passes. -/
noncomputable def guarded {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {p : D → Bool} {f : D → List Y}
    (P : Test e p) (M : TM2ComputableInPolyTime e id f) :
    TM2ComputableInPolyTime e id (fun d => if p d then f d else []) := by
  let flag := thenWord P (mapLetters (Sum.inl : Bool → Bool ⊕ Y))
  let payload := thenWord M (mapLetters (Sum.inr : Y → Bool ⊕ Y))
  let both := append flag payload
  refine uniform (thenWord both (Stream.compiler (gateSpec Y))) (fun d => ?_)
  exact gate_payload (p d) (f d)

noncomputable def notTest {D X : Type} {e : D → List X} {p : D → Bool} (P : Test e p) : Test e (fun d => !(p d)) :=
  uniform (thenWord P (mapLetters Bool.not)) (fun _ => rfl)

def andSpec : Stream.Spec Bool Bool Bool where
  initial := true
  action state bit := ([],state && bit)
  finish state := [state]

noncomputable def andTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d && q d) := by
  refine uniform (thenWord (append P Q) (Stream.compiler andSpec)) (fun d => ?_)
  change [true && p d && q d]=_
  rw [Bool.true_and]

noncomputable def orTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d || q d) :=
  uniform (notTest (andTest (notTest P) (notTest Q))) (fun d => by change [!(!p d && !q d)]=[p d || q d]; cases p d <;> cases q d <;> rfl)

def anySpec : Stream.Spec Bool Bool Bool where
  initial := false
  action state bit := ([],state || bit)
  finish state := [state]

theorem any_run (b : Bool) (xs : List Bool) :
    Stream.runFrom anySpec b xs=[b || xs.any id] := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    change Stream.runFrom anySpec (b||x) xs=_
    rw [ih]
    simp [Bool.or_assoc]

end PathExtension.WordOps

namespace PathExtension.PointQuery
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps

abbrev At {D X : Type} (e : D → List X) := (d : D) × Fin (e d).length

def pointed {D X : Type} (e : D → List X) (p : At e) := Focus.point (e p.1) p.2.val
def positions {D X : Type} (e : D → List X) (d : D) : List (At e) :=
  (List.finRange (e d).length).map (fun i => ⟨d,i⟩)

theorem points_exact {D X : Type} (e : D → List X) (d : D) :
    Records.pack (Focus.rows (e d))=Records.framed (pointed e) (positions e d) := by
  rw [Focus.rows_positions]
  simp only [Records.framed,positions,List.map_map,Function.comp_def,pointed]

/-- The loop body may assume its input is a valid one-position marking. Its source
type retains the original object and the index, even when source letters repeat. -/
noncomputable def generate {D X : Type} [Inhabited X] [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime e (Records.framed (pointed e)) (positions e) := by
  let base := Interop.reindex e (Focus.compiler X)
  refine {base with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,points_exact] using base.outputsFun d

noncomputable def each {D X Y : Type} [Inhabited X] [Fintype X] [Fintype Y] {e : D → List X}
    {f : At e → List Y} (M : TM2ComputableInPolyTime (pointed e) id f) :
    TM2ComputableInPolyTime e id (fun d => (positions e d).flatMap f) := by
  let witness := WordProgram.composition (generate e) (batch M)
  exact Classical.choice witness

noncomputable def existsPos {D X : Type} [Inhabited X] [Fintype X] {e : D → List X}
    {f : At e → Bool} (M : Test (pointed e) f) : Test e (fun d => (positions e d).any f) := by
  let answers := each M
  refine uniform (thenWord answers (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false ((positions e d).flatMap fun p => [f p])=_
  rw [any_run]
  simp

def scanSpec {S X Y : Type} (initial : S) (step : S → X → S) (emit : S → List Y) :
    Stream.Spec S X Y where
  initial := initial
  action q x := ([],step q x)
  finish := emit

theorem scan_eq {S X Y : Type} (initial q : S) (step : S → X → S) (emit : S → List Y) (xs : List X) :
    Stream.runFrom (scanSpec initial step emit) q xs=emit (xs.foldl step q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

noncomputable def scan {D S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (e : D → List X)
    (q : S) (step : S → X → S) (emit : S → List Y) :
    TM2ComputableInPolyTime e id (fun d => emit ((e d).foldl step q)) :=
  uniform (Interop.reindex e (Stream.compiler (scanSpec q step emit)))
    (fun d => scan_eq _ _ _ _ (e d))

def markedOutput {X Y : Type} (f : X → List Y) (m : Focus.Mark X) := if m.2 then f m.1 else []

theorem clear_output {X Y : Type} (f : X → List Y) (xs : List X) :
    (xs.map Focus.clear).flatMap (markedOutput f)=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem one_output {X Y : Type} (f : X → List Y) (xs : List X) (i : Fin xs.length) :
    (Focus.point xs i.val).flatMap (markedOutput f)=f (xs.get i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change f x++(xs.map Focus.clear).flatMap (markedOutput f)=f x
      rw [clear_output,List.append_nil]
    · exact ih j

noncomputable def letter {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (f : X → List Y) :
    TM2ComputableInPolyTime (pointed e) id (fun p => f ((e p.1).get p.2)) :=
  uniform (Interop.reindex (pointed e) (substitute (markedOutput f))) (fun p => one_output f (e p.1) p.2)

theorem erase_point {X : Type} (w : List X) (i : ℕ) : (Focus.point w i).map Prod.fst=w := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih => cases i with
    | zero => simp [Focus.point,Focus.chosen,Focus.clear,List.map_map,Function.comp_def]
    | succ i => exact congrArg (x::·) (ih i)

noncomputable def forget {D X : Type} [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime (pointed e) e Sigma.fst := by
  let M := Interop.reindex (pointed e) (mapLetters (Prod.fst : Focus.Mark X → X))
  refine {M with outputsFun := fun p => ?_}
  have eq : (pointed e p).map Prod.fst=e p.1 := erase_point _ _
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun p

end PathExtension.PointQuery

namespace PathExtension.BoundedRows
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps PointQuery

abbrev Cell (X : Type) := X ⊕ Unit
def tick {X : Type} : Cell X := .inr ()
instance (X : Type) : Inhabited (Cell X) := ⟨tick⟩
def ticks (n : ℕ) := List.replicate n ()
abbrev Unary {D X : Type} (e : D → List X) (f : D → ℕ) := TM2ComputableInPolyTime e ticks f

/-- A fresh unary counter follows the original input on a disjoint alphabet. -/
def extend {D X : Type} (e : D → List X) (d : D) (n : ℕ) : List (Cell X) :=
  (e d).map Sum.inl ++ List.replicate n tick

abbrev Ix {D : Type} (b : D → ℕ) := (d : D) × Fin (b d)
def inner {D X : Type} (e : D → List X) (b : D → ℕ) (q : Ix b) := extend e q.1 q.2.val
def indices {D : Type} (b : D → ℕ) (d : D) : List (Ix b) := (List.finRange (b d)).map (fun i => ⟨d,i⟩)
def combined {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) := extend e d (b d)

noncomputable def combinedMachine {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} (B : Unary e b) :
    TM2ComputableInPolyTime e id (combined e b) := by
  let l := Interop.reindex e (mapLetters (Sum.inl : X → Cell X))
  let raw : TM2ComputableInPolyTime e id (fun d => ticks (b d)) := {B with outputsFun := B.outputsFun}
  let r := thenWord raw (mapLetters (fun _ : Unit => (tick : Cell X)))
  refine uniform (append l r) (fun d => ?_)
  change (e d).map Sum.inl ++ (List.replicate (b d) ()).map _=_
  simp [combined,extend]

def takeSpec (X : Type) : Stream.Spec Bool (Focus.Mark (Cell X)) (Option (Cell X)) where
  initial := true
  action active m := match m.1 with
    | .inl x => ([some (.inl x)],active)
    | .inr _ => (if active && !m.2 then [some tick] else [],active && !m.2)
  finish _ := [none]

def object {X : Type} (x : X) : Focus.Mark (Cell X) := Focus.clear (.inl x)

theorem take_objects {X : Type} (xs : List X) (tail : List (Focus.Mark (Cell X))) :
    Stream.runFrom (takeSpec X) true (xs.map object++tail)=
      (xs.map (some ∘ Sum.inl))++Stream.runFrom (takeSpec X) true tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (some (Sum.inl x)::·) ih

theorem take_ticks (X : Type) (i : ℕ) (tail : List (Focus.Mark (Cell X))) :
    Stream.runFrom (takeSpec X) true (List.replicate i (Focus.clear tick)++tail)=
    List.replicate i (some tick)++Stream.runFrom (takeSpec X) true tail := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]; exact congrArg (some tick::·) ih

theorem stop_ticks (X : Type) (i : ℕ) :
    Stream.runFrom (takeSpec X) false (List.replicate i (Focus.clear tick))=[none] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ]; exact ih

theorem point_prefix {A : Type} (xs ys : List A) (j : ℕ) :
    Focus.point (xs++ys) (xs.length+j)=xs.map Focus.clear++Focus.point ys j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.map_cons,List.cons_append]
    exact congrArg (Focus.clear x::·) ih

theorem point_repeat {A : Type} (a : A) (i k : ℕ) :
    Focus.point (List.replicate (i+1+k) a) i=List.replicate i (Focus.clear a)++Focus.chosen a::List.replicate k (Focus.clear a) := by
  induction i with
  | zero => rw [Nat.zero_add,Nat.one_add,List.replicate_succ]; simp [Focus.point]
  | succ i ih =>
    rw [show i.succ+1+k=(i+1+k)+1 by omega,List.replicate_succ,List.replicate_succ (n:=i)]
    exact congrArg (Focus.clear a::·) ih

def chunk {X : Type} (xs : List (Cell X)) := xs.map some++[none]

theorem take_index {D X : Type} (e : D → List X) (d : D) (n i : ℕ) (hi : i<n) :
    Stream.run (takeSpec X) (Focus.point (extend e d n) ((e d).length+i))=chunk (extend e d i) := by
  let k := n-(i+1)
  have hn : n=i+1+k := by dsimp [k]; omega
  rw [extend,show (e d).length=((e d).map (Sum.inl : X → Cell X)).length by simp,point_prefix,hn,point_repeat]
  change Stream.runFrom (takeSpec X) true (((e d).map Sum.inl).map Focus.clear++_)=_
  have h : ((e d).map (Sum.inl : X → Cell X)).map Focus.clear=(e d).map object := by rw [List.map_map]; rfl
  rw [h,take_objects,take_ticks]
  change (e d).map (some ∘ Sum.inl)++(List.replicate i (some tick)++Stream.runFrom (takeSpec X) false (List.replicate k (Focus.clear tick)))=_
  rw [stop_ticks]
  simp [chunk,extend,List.map_append,List.map_map,List.append_assoc]

def isTick {X : Type} : Cell X → Bool
  | .inl _ => false
  | .inr _ => true

def before {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) : List (Option (Cell X)) :=
  if isTick ((combined e b p.1).get p.2) then
    Stream.run (takeSpec X) (pointed (combined e b) p) else []

noncomputable def beforeMachine {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    TM2ComputableInPolyTime (pointed (combined e b)) id (before e b) :=
  guarded (letter (combined e b) (fun c => [isTick c]))
    (Interop.reindex (pointed (combined e b)) (Stream.compiler (takeSpec X)))

end PathExtension.BoundedRows

namespace PathExtension.BoundedRows
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps PointQuery

theorem sum_len {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (combined e b d).length=(e d).length+b d := by simp [combined,extend]

def segment {D X : Type} (e : D → List X) (d : D) (j : ℕ) :=
  if j<(e d).length then [] else chunk (extend e d (j-(e d).length))

theorem before_eq {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) :
    before e b p=segment e p.1 p.2.val := by
  obtain ⟨d,j⟩ := p
  have size : j.val < (e d).length+b d := j.isLt.trans_le (sum_len e b d).le
  by_cases h : j.val<(e d).length
  · have ht : isTick ((combined e b d).get j)=false := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=false
      erw [List.getElem_append_left (by simpa using h),List.getElem_map]; rfl
    simp only [before,ht,Bool.false_eq_true,if_false,segment,if_pos h]
  · have ht : isTick ((combined e b d).get j)=true := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=true
      erw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),List.getElem_replicate]; rfl
    simp only [before,ht,if_true,segment,if_neg h]
    let k := j.val-(e d).length
    have eq : j.val=(e d).length+k := by dsimp [k]; omega
    change Stream.run (takeSpec X) (Focus.point (extend e d (b d)) j.val)=chunk (extend e d k)
    conv_lhs => rw [eq]
    exact take_index e d _ _ (by dsimp [k]; omega)

theorem flat_indices {Y : Type} (n : ℕ) (f : ℕ → List Y) :
    (List.finRange n).flatMap (fun i => f i.val)=(List.range n).flatMap f := by
  have h : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← h,List.flatMap_map]

theorem prefix_skip {D X : Type} (e : D → List X) (d : D) (n : ℕ) :
    (List.range ((e d).length+n)).flatMap (segment e d)=(List.range n).flatMap (fun i => chunk (extend e d i)) := by
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  have skip : (List.range (e d).length).flatMap (segment e d)=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj; simp [segment,List.mem_range.mp hj]
  rw [skip,List.nil_append]
  congr 1
  funext j
  simp [segment]

theorem index_records {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (positions (combined e b) d).flatMap (before e b)=Records.framed (inner e b) (indices b d) := by
  have first : (positions (combined e b) d).flatMap (before e b)=
      (List.finRange (combined e b d).length).flatMap (fun j => segment e d j.val) := by
    rw [positions,List.flatMap_map]
    congr 1
    funext j; exact before_eq e b ⟨d,j⟩
  have last : Records.framed (inner e b) (indices b d)=
      (List.finRange (b d)).flatMap (fun j => chunk (extend e d j.val)) := by
    simp only [Records.framed,Records.pack,indices,List.map_map,List.flatMap_map]
    rfl
  rw [first,last,flat_indices _ (segment e d),flat_indices _ (fun j => chunk (extend e d j)),sum_len,prefix_skip]

/-- Produce one terminated context record with its unary index for every i < b(d).
The simulation of the body therefore only needs a specification on valid indices. -/
noncomputable def indexMachine {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} (B : Unary e b) :
    TM2ComputableInPolyTime e (Records.framed (inner e b)) (indices b) := by
  let encoding := combinedMachine B
  let typed : TM2ComputableInPolyTime e (combined e b) id := {encoding with outputsFun := encoding.outputsFun}
  let scan := each (beforeMachine e b)
  let both := Classical.choice (WordProgram.composition typed scan)
  refine {both with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,index_records] using both.outputsFun d

def collect {D : Type} {Y : Type} (b : D → ℕ) (body : Ix b → List Y) (d : D) :=
  (List.finRange (b d)).flatMap fun i => body ⟨d,i⟩

noncomputable def loop {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {b : D → ℕ}
    {f : Ix b → List Y} (B : Unary e b) (M : TM2ComputableInPolyTime (inner e b) id f) :
    TM2ComputableInPolyTime e id (collect b f) := by
  let both := Classical.choice (WordProgram.composition (indexMachine B) (batch M))
  refine uniform both (fun d => ?_)
  change ((List.finRange (b d)).map _).flatMap f=_
  rw [List.flatMap_map]; rfl

end PathExtension.BoundedRows

namespace PathExtension.UnaryOps
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps BoundedRows

def raw {D X : Type} {e : D → List X} {f : D → ℕ} (M : Unary e f) :
    TM2ComputableInPolyTime e id (fun d => ticks (f d)) := {M with outputsFun := M.outputsFun}

def typed {D X : Type} {e : D → List X} {f : D → ℕ} (M : TM2ComputableInPolyTime e id (fun d => ticks (f d))) :
    Unary e f := {M with outputsFun := M.outputsFun}

theorem unitWord (xs : List Unit) : xs=ticks xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; exact congrArg (()::·) ih

noncomputable def fromLength {D X : Type} {e : D → List X} {f : D → ℕ} {out : D → List Unit}
    (M : TM2ComputableInPolyTime e id out) (h : ∀ d,(out d).length=f d) : Unary e f :=
  typed (uniform M (fun d => (unitWord (out d)).trans (congrArg ticks (h d))))

noncomputable def constNat {D X : Type} [Fintype X] (e : D → List X) (n : ℕ) : Unary e (fun _ => n) :=
  typed (constant e (ticks n))

noncomputable def size {D X : Type} [Fintype X] (e : D → List X) : Unary e (fun d => (e d).length) :=
  fromLength (Interop.reindex e (mapLetters (fun _ : X => ()))) (fun _ => List.length_map ..)

noncomputable def add {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d+g d) :=
  fromLength (append (raw F) (raw G)) (fun _ => by simp [ticks])

def dropTicks {X : Type} : Cell X → List X
  | .inl x => [x]
  | .inr _ => []

def keepTicks {X : Type} : Cell X → List Unit
  | .inl _ => []
  | .inr _ => [()]

theorem base_drop {X : Type} (xs : List X) : (xs.map Sum.inl).flatMap dropTicks=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

theorem base_skip {X : Type} (xs : List X) : (xs.map Sum.inl).flatMap keepTicks=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem ticks_drop (X : Type) (i : ℕ) : (List.replicate i (tick : Cell X)).flatMap dropTicks=[] := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem ticks_keep (X : Type) (i : ℕ) : (List.replicate i (tick : Cell X)).flatMap keepTicks=ticks i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (()::·) ih

noncomputable def outer {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    TM2ComputableInPolyTime (inner e b) e Sigma.fst := by
  let M := Interop.reindex (inner e b) (substitute dropTicks)
  refine {M with outputsFun := fun q => ?_}
  have eq : (inner e b q).flatMap dropTicks=e q.1 := by
    rw [BoundedRows.inner,extend,List.flatMap_append,base_drop,ticks_drop,List.append_nil]
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun q

noncomputable def counter {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    Unary (inner e b) (fun q => q.2.val) := by
  apply typed
  refine uniform (Interop.reindex (inner e b) (substitute keepTicks)) (fun q => ?_)
  change (inner e b q).flatMap keepTicks=_
  rw [BoundedRows.inner,extend,List.flatMap_append,base_skip,ticks_keep,List.nil_append]

noncomputable def lift {D X E Y : Type} [Fintype X] {e : D → List X} {o : E → List Y} {f : D → E}
    (b : D → ℕ) (M : TM2ComputableInPolyTime e o f) :
    TM2ComputableInPolyTime (inner e b) o (fun q => f q.1) := by
  let both := WordProgram.composition (outer e b) M
  exact Classical.choice both

theorem collect_const {D Y : Type} (b : D → ℕ) (f : D → List Y) (d : D) :
    (collect b (fun q => f q.1) d).length=b d*(f d).length := by
  simp [collect,List.length_flatMap]

noncomputable def mul {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d*g d) := by
  let body := lift f (raw G)
  refine fromLength (loop F body) (fun d => ?_)
  rw [collect_const f (fun d => ticks (g d)) d]
  simp [ticks]

noncomputable def listEq {D X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {e : D → List X} {f g : D → List Y}
    (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) : Test e (fun d => decide (f d=g d)) := by
  let l := thenWord F (mapLetters (some : Y → Option Y))
  let r := thenWord G (mapLetters (some : Y → Option Y))
  let enc := append (append l (constant e [none])) r
  let align := uniform enc (g:=fun d => CompareWords.encoding Y (f d,g d)) (fun d => by
    change ((f d).map some++[none])++(g d).map some=_
    simp [CompareWords.encoding,List.append_assoc])
  let paired : TM2ComputableInPolyTime e (CompareWords.encoding Y) (fun d => (f d,g d)) :=
    {align with outputsFun := align.outputsFun}
  let both := Pipeline.compose paired (CompareWords.compiler Y)
  exact {both with outputsFun := both.outputsFun}

noncomputable def eqNat {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d=g d)) := by
  refine uniform (listEq (raw F) (raw G)) (fun d => ?_)
  change [decide (ticks (f d)=ticks (g d))]=_
  have eq : ticks (f d)=ticks (g d) ↔ f d=g d := by
    constructor
    · intro h; simpa [ticks] using congrArg List.length h
    · exact congrArg ticks
  simp only [eq]

end PathExtension.UnaryOps

namespace PathExtension.UnaryOps
open Turing
open WordOps BoundedRows
open WordProgram (uniform thenWord)

noncomputable def existsN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Test e (fun d => (List.finRange (b d)).any fun i => p ⟨d,i⟩) := by
  let checks := loop B P
  refine uniform (thenWord checks (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false (collect b (fun q => [p q]) d)=_
  rw [any_run]
  simp [collect]

noncomputable def lt {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d<g d)) := by
  let test := eqNat (counter e g) (lift g F)
  refine uniform (existsN G test) (fun d => ?_)
  apply congrArg List.singleton
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨i,eq⟩; exact eq ▸ i.isLt
  · intro h; exact ⟨⟨f d,h⟩,rfl⟩

noncomputable def le {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d≤g d)) := by
  refine uniform (notTest (lt G F)) (fun d => ?_)
  change [!decide (g d<f d)]=[decide (f d≤g d)]
  by_cases h : f d≤g d <;> simp_all

noncomputable def count {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Unary e (fun d => (List.finRange (b d)).countP fun i => p ⟨d,i⟩) := by
  let emit := guarded P (constant (BoundedRows.inner e b) [()])
  refine fromLength (loop B emit) (fun d => ?_)
  change ((List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then [()] else [])).length=_
  generalize List.finRange (b d)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p ⟨d,x⟩=true <;> simp [List.flatMap_cons,h,ih]

theorem select_only {A Y : Type} [DecidableEq A] (xs : List A) (x : A) (v : A → List Y)
    (nd : xs.Nodup) (mem : x∈xs) : xs.flatMap (fun i => if i=x then v i else [])=v x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    by_cases h : y=x
    · subst y
      have tail : ys.flatMap (fun i => if i=x then v i else [])=[] :=
        List.flatMap_eq_nil_iff.mpr fun z hz => by
          have ne : z≠x := fun e => fresh (e ▸ hz)
          simp only [if_neg ne]
      simp [List.flatMap_cons,tail]
    · have later := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simp [List.flatMap_cons,h,ih unique later]

/-- Recover a uniquely specified, bounded unary value. The body may test the
candidate against the original input with any verified polynomial-time machine. -/
noncomputable def findNat {D X : Type} [Fintype X] {e : D → List X} {b f : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) (small : ∀ d,f d<b d)
    (spec : ∀ q : Ix b,p q=true ↔ q.2.val=f q.1) : Unary e f := by
  let emit := guarded P (raw (counter e b))
  refine typed (uniform (loop B emit) (fun d => ?_))
  let k : Fin (b d) := ⟨f d,small d⟩
  have eq (i : Fin (b d)) : p ⟨d,i⟩=true ↔ i=k := (spec ⟨d,i⟩).trans (show i.val=k.val ↔ i=k from Fin.ext_iff.symm)
  change (List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then ticks i.val else [])=ticks (f d)
  simp only [eq]
  exact select_only _ k (fun i => ticks i.val) (List.nodup_finRange _) (List.mem_finRange _)

noncomputable def succ {D X : Type} [Fintype X] {e : D → List X} {f : D → ℕ} (F : Unary e f) :
    Unary e (fun d => f d+1) := add F (constNat e 1)

noncomputable def branch {D X : Type} [Fintype X] {e : D → List X} {p : D → Bool} {f g : D → ℕ}
    (P : Test e p) (F : Unary e f) (G : Unary e g) : Unary e (fun d => if p d then f d else g d) := by
  refine typed (uniform (append (guarded P (raw F)) (guarded (notTest P) (raw G))) (fun d => ?_))
  cases p d <;> simp

end PathExtension.UnaryOps

namespace PathExtension.UnaryOps
open Turing WordOps BoundedRows
open WordProgram (uniform)

noncomputable def sub {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d-g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let test := orTest (andTest (le a b) (eqNat i zero)) (eqNat (add i b) a)
  refine findNat (succ F) test (fun d => by omega) (fun q => ?_)
  change (decide (f q.1≤g q.1) && decide (q.2.val=0) || decide (q.2.val+g q.1=f q.1))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]; omega

theorem quotient_test (a b i : ℕ) :
    (b=0 ∧ i=0 ∨ 0<b ∧ i*b≤a ∧ a<(i+1)*b) ↔ i=a/b := by
  by_cases eq : b=0
  · subst b; simp
  · have pos := Nat.pos_of_ne_zero eq
    simp only [eq,false_and,false_or,pos,true_and]
    constructor
    · rintro ⟨lo,hi⟩; exact (Nat.div_eq_of_lt_le lo hi).symm
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

noncomputable def div {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d/g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let none := andTest (eqNat b zero) (eqNat i zero)
  let some := andTest (lt zero b) (andTest (le (mul i b) a) (lt a (mul (succ i) b)))
  refine findNat (succ F) (orTest none some) (fun d => Nat.lt_succ_of_le (Nat.div_le_self _ _)) (fun q => ?_)
  change (decide (g q.1=0) && decide (q.2.val=0) ||
    (decide (0<g q.1) && (decide (q.2.val*g q.1≤f q.1) && decide (f q.1<(q.2.val+1)*g q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact quotient_test _ _ _

noncomputable def mod {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d%g d) := by
  let M := sub F (mul G (div F G))
  have eq : (fun d => f d-g d*(f d/g d))=(fun d => f d%g d) := by
    funext d
    have h := Nat.mod_add_div (f d) (g d)
    omega
  exact eq ▸ M

end PathExtension.UnaryOps

namespace PathExtension.WordLookup
open Turing
open WordOps BoundedRows PointQuery
open WordProgram (uniform thenWord)
open UnaryOps (raw)

def indexSpec (X : Type) : Stream.Spec Bool (Focus.Mark X) Unit where
  initial := true
  action b m := (if b && !m.2 then [()] else [],b && !m.2)
  finish _ := []

theorem exhausted {X : Type} (xs : List (Focus.Mark X)) :
    Stream.runFrom (indexSpec X) false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem pointIndex {X : Type} (xs : List X) (i : Fin xs.length) :
    Stream.runFrom (indexSpec X) true (Focus.point xs i.val)=ticks i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact exhausted _
    · exact congrArg (()::·) (ih j)

noncomputable def pointNat {D X : Type} [Fintype X] (e : D → List X) :
    Unary (pointed e) (fun q => q.2.val) := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex (pointed e) (Stream.compiler (indexSpec X))) (fun q => ?_)
  exact pointIndex (e q.1) q.2

noncomputable def liftPoint {D E X Y : Type} [Fintype X] {e : D → List X} {o : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime e o f) : TM2ComputableInPolyTime (pointed e) o (fun q => f q.1) := by
  let both := WordProgram.composition (forget e) M
  exact Classical.choice both

theorem unique_index {X Y : Type} (xs : List X) (k : ℕ) (emit : X → List Y) :
    (List.finRange xs.length).flatMap (fun i => if i.val=k then emit (xs.get i) else []) =
    xs[k]?.elim [] emit := by
  by_cases h : k<xs.length
  · let j : Fin xs.length := ⟨k,h⟩
    have eq (i : Fin xs.length) : i.val=k ↔ i=j := (show i.val=j.val ↔ i=j from Fin.ext_iff.symm)
    rw [List.getElem?_eq_getElem h]
    simp only [eq,Option.elim_some]
    exact UnaryOps.select_only _ j (fun i => emit (xs.get i)) (List.nodup_finRange _) (List.mem_finRange _)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    have ne : i.val≠k := fun eq => h (eq ▸ i.isLt)
    simp only [if_neg ne]

/-- Indexed symbol lookup can emit a finite word. Out-of-range indices emit no symbols. -/
noncomputable def atIndex {D X Y : Type} [Fintype X] [Inhabited X] [Fintype Y] {e : D → List X} {f : D → ℕ}
    (F : Unary e f) (emit : X → List Y) :
    TM2ComputableInPolyTime e id (fun d => (e d)[f d]?.elim [] emit) := by
  let hit := UnaryOps.eqNat (pointNat e) (liftPoint F)
  let take := guarded hit (letter e emit)
  refine uniform (each take) (fun d => ?_)
  change ((List.finRange (e d).length).map _).flatMap _=_
  rw [List.flatMap_map]
  simpa only [Function.comp_apply,decide_eq_true_eq] using unique_index (e d) (f d) emit

end PathExtension.WordLookup

namespace PathExtension.WordLookup
open Turing
open WordOps BoundedRows
open WordProgram (uniform thenWord substitute)

def pair {Y : Type} (p : List Y × ℕ) := extend Prod.fst p p.2

noncomputable def pairIndex (Y : Type) [Fintype Y] : Unary (@pair Y) Prod.snd := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex pair (substitute (@UnaryOps.keepTicks Y))) (fun p => ?_)
  change (extend Prod.fst p p.2).flatMap UnaryOps.keepTicks=ticks p.2
  rw [extend,List.flatMap_append,UnaryOps.base_skip,UnaryOps.ticks_keep,List.nil_append]

def extract {Y Z : Type} (f : Y → List Z) : Cell Y → List Z
  | .inl y => f y
  | .inr _ => []

theorem pair_eval {Y Z : Type} (xs : List Y) (i : ℕ) (emit : Y → List Z) :
    (pair (xs,i))[i]?.elim [] (extract emit)=xs[i]?.elim [] emit := by
  by_cases valid : i<xs.length
  · have valid' : i<(pair (xs,i)).length := by simp [pair,extend]; omega
    rw [List.getElem?_eq_getElem valid',List.getElem?_eq_getElem valid]
    change extract emit ((xs.map Sum.inl++List.replicate i tick)[i]'valid')=_
    erw [List.getElem_append_left (by simpa using valid),List.getElem_map]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt valid)]
    unfold pair extend
    simp only [List.getElem?_append,List.length_map,if_neg valid]
    cases h : (List.replicate i (tick : Cell Y))[i-xs.length]? with
    | none => rfl
    | some s =>
      have mem := List.mem_of_getElem? h
      have eq := List.eq_of_mem_replicate mem
      subst s; rfl

noncomputable def load {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    TM2ComputableInPolyTime e pair (fun d => (w d,i d)) := by
  let l := thenWord W (mapLetters (Sum.inl : Y → Cell Y))
  let r := thenWord (UnaryOps.raw I) (mapLetters (fun _ : Unit => (tick : Cell Y)))
  let enc := uniform (append l r) (g:=fun d => pair (w d,i d)) (fun d => by
    change (w d).map Sum.inl ++ (List.replicate (i d) ()).map _=_
    simp [pair,extend])
  exact {enc with outputsFun := enc.outputsFun}

noncomputable def lookup {D X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) (emit : Y → List Z) :
    TM2ComputableInPolyTime e id (fun d => (w d)[i d]?.elim [] emit) := by
  let get := atIndex (pairIndex Y) (extract emit)
  let both := Classical.choice (WordProgram.composition (load W I) get)
  exact uniform both (fun d => pair_eval (w d) (i d) emit)

noncomputable def bit {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    Test e (fun d => (w d)[i d]?.getD false) := by
  let read := lookup W I (fun b => [b])
  refine uniform (thenWord read (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false ((w d)[i d]?.elim [] (fun b => [b]))=[(w d)[i d]?.getD false]
  cases (w d)[i d]? with
  | none => rfl
  | some b => cases b <;> rfl

end PathExtension.WordLookup

namespace PathExtension.RankSelect
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

def indices (p : ℕ → Bool) (b : ℕ) := (List.range b).filter p
def count (p : ℕ → Bool) (b : ℕ) := (indices p b).length
def nth (p : ℕ → Bool) (b k : ℕ) := (indices p b)[k]?.getD 0

theorem member {p : ℕ → Bool} {b i : ℕ} : i∈indices p b ↔ i<b ∧ p i=true := by
  simp [indices]

theorem rank_hit {p : ℕ → Bool} {i b : ℕ} (hi : i<b) (hp : p i=true) :
    (indices p b)[count p i]?=some i := by
  let k := b-(i+1)
  have split : b=(i+1)+k := by dsimp [k]; omega
  have words : indices p b=indices p i++i::((List.range k).map (i+1+·)).filter p := by
    rw [split,indices,List.range_add,List.range_succ,List.filter_append,List.filter_append]
    simp [indices,hp,List.append_assoc]
  rw [words]
  simp [count]

theorem lookup_iff {p : ℕ → Bool} {b k i : ℕ} :
    (indices p b)[k]?=some i ↔ i<b ∧ p i=true ∧ count p i=k := by
  constructor
  · intro h
    obtain ⟨hi,hp⟩ := member.mp (List.mem_of_getElem? h)
    have eq := (rank_hit hi hp).trans h.symm
    have hk : count p i<(indices p b).length := by
      by_contra! nh
      have no := List.getElem?_eq_none nh
      rw [rank_hit hi hp] at no; cases no
    exact ⟨hi,hp,(List.getElem?_inj hk ((List.nodup_range.filter _))).mp eq⟩
  · rintro ⟨hi,hp,rfl⟩; exact rank_hit hi hp

theorem nth_bound (p : ℕ → Bool) (b k : ℕ) : nth p b k<b+1 := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none => simp
  | some i => exact Nat.lt_succ_of_lt (lookup_iff.mp h).1

theorem nth_spec (p : ℕ → Bool) (b k i : ℕ) :
    (count p b≤k ∧ i=0 ∨ i<b ∧ p i=true ∧ count p i=k) ↔ i=nth p b k := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none =>
    have out : count p b≤k := List.getElem?_eq_none_iff.mp h
    have no : ¬(i<b ∧ p i=true ∧ count p i=k) := by
      intro t; have yes := lookup_iff.mpr t; rw [h] at yes; cases yes
    simp [out,no]
  | some j =>
    have inBounds : k<count p b := by
      by_contra! out
      have no : (indices p b)[k]?=none := List.getElem?_eq_none out
      rw [h] at no; cases no
    rw [←lookup_iff,h]
    simp [Nat.not_le_of_lt inBounds,eq_comm]

/-- A predicate on natural-number positions whose operands may come from any
polynomial-time context. The base projection supplies the original data. -/
structure Mask {D X : Type} (e : D → List X) (p : D → ℕ → Bool) where
  test : ∀ {C A : Type} [Fintype A] {enc : C → List A} {base : C → D} {j : C → ℕ},
    TM2ComputableInPolyTime enc e base → Unary enc j → Test enc (fun c => p (base c) (j c))

noncomputable def prefixCount {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) :
    Unary enc (fun c => count (p (s c)) (b c)) := by
  let test := P.test (lift b S) (counter enc b)
  let M := UnaryOps.count B test
  have eq (c : C) : (List.finRange (b c)).countP (fun i => p (s c) i.val)=count (p (s c)) (b c) := by
    have vals : (List.finRange (b c)).map Fin.val=List.range (b c) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp
    rw [count,indices,← vals,←List.countP_eq_length_filter,List.countP_map]
    rfl
  exact funext eq ▸ M

noncomputable def selectMachine {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b k : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) (K : Unary enc k) :
    Unary enc (fun c => nth (p (s c)) (b c) (k c)) := by
  let bound := fun c => b c+1
  let i := counter enc bound
  let base := lift bound S
  let zero := constNat (BoundedRows.inner enc bound) 0
  let endAt := lift bound B
  let desired := lift bound K
  let missing := andTest (le (prefixCount P base endAt) desired) (eqNat i zero)
  let found := andTest (lt i endAt) (andTest (P.test base i) (eqNat (prefixCount P base i) desired))
  refine findNat (succ B) (orTest missing found) (fun c => nth_bound _ _ _) (fun q => ?_)
  change (decide (count (p (s q.1)) (b q.1)≤k q.1) && decide (q.2.val=0) ||
    (decide (q.2.val<b q.1) && (p (s q.1) q.2.val && decide (count (p (s q.1)) q.2.val=k q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact nth_spec _ _ _ _

end PathExtension.RankSelect

namespace PathExtension.GraphLayout
open BoundedRows
/-- Each candidate either names a real vertex or is skipped. Path candidates work
the same way. The ordering condition fixes the project's unary and one-hot encoding. -/
structure Layout (D : Type) where
  n : D → ℕ
  vbound : D → ℕ
  pbound : D → ℕ
  vertex : (d : D) → Fin (vbound d) → Option (Fin (n d))
  vertex_order : ∀ d,(List.finRange (vbound d)).filterMap (vertex d)=List.finRange (n d)
  path : (d : D) → Fin (pbound d) → Option (Fin 4 → Fin (n d))
  edge : (d : D) → Fin (n d) → Fin (n d) → Bool

namespace Layout
variable {D : Type} (L : Layout D)
def paths (d : D) := (List.finRange (L.pbound d)).filterMap (L.path d)
def header (q : Ix L.vbound) := (L.vertex q.1 q.2).elim [] (fun _ => [true])
def afterV (q : Ix L.vbound) := L.vbound q.1
def afterP (q : Ix L.pbound) := L.vbound q.1

def cell (q : Ix L.afterV) : List Bool :=
  (L.vertex q.1.1 q.1.2).elim [] fun u => (L.vertex q.1.1 q.2).elim [] fun v => [L.edge q.1.1 u v]

def label (j : Fin 4) (q : Ix L.afterP) : List Bool :=
  (L.path q.1.1 q.1.2).elim [] fun p => (L.vertex q.1.1 q.2).elim [] fun v => [decide (v=p j)]

def row (q : Ix L.vbound) := collect L.afterV L.cell q
def oneLabel (j : Fin 4) (q : Ix L.pbound) := collect L.afterP (L.label j) q
def labels (q : Ix L.pbound) := L.oneLabel 0 q ++ L.oneLabel 1 q ++ L.oneLabel 2 q ++ L.oneLabel 3 q

def word (d : D) := collect L.vbound L.header d ++ [false] ++ collect L.vbound L.row d ++ collect L.pbound L.labels d

theorem selected {A B Y : Type} (xs : List A) (get : A → Option B) (f : B → List Y) :
    xs.flatMap (fun x => (get x).elim [] f)=(xs.filterMap get).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : get x <;> simp [List.flatMap_cons,h,ih]

theorem singles {A Y : Type} (xs : List A) (f : A → Y) : xs.flatMap (fun x => [f x])=xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x::·) ih

theorem header_exact (d : D) : collect L.vbound L.header d=List.replicate (L.n d) true := by
  change (List.finRange (L.vbound d)).flatMap (fun i => (L.vertex d i).elim [] (fun _ => [true]))=_
  rw [selected,L.vertex_order,singles _ (fun _ => true)]
  simp

theorem row_exact (d : D) (i : Fin (L.vbound d)) :
    L.row ⟨d,i⟩=(L.vertex d i).elim [] (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  unfold row collect cell afterV
  cases h : L.vertex d i with
  | none => simp [h]
  | some u =>
    simp only [h,Option.elim_some]
    rw [selected,L.vertex_order,singles]

theorem matrix_exact (d : D) : collect L.vbound L.row d =
    (List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  simp only [collect,L.row_exact]
  rw [selected,L.vertex_order]

theorem oneLabel_exact (j : Fin 4) (d : D) (i : Fin (L.pbound d)) :
    L.oneLabel j ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange (L.n d)).map (fun v => decide (v=p j))) := by
  unfold oneLabel collect label afterP
  cases h : L.path d i with
  | none => simp [h]
  | some p =>
    simp only [h,Option.elim_some]
    rw [selected _ (L.vertex d) (fun v => [decide (v=p j)]),L.vertex_order,singles _ (fun v => decide (v=p j))]

theorem labels_exact (d : D) (i : Fin (L.pbound d)) :
    L.labels ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [labels,oneLabel_exact]
  cases h : L.path d i with
  | none => rfl
  | some p =>
    change (_++_++_++_)=List.flatMap _ [0,1,2,3]
    simp [List.append_assoc]

theorem paths_exact (d : D) : collect L.pbound L.labels d = (L.paths d).flatMap (fun p =>
    (List.finRange 4).flatMap fun j => (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [collect,L.labels_exact,paths]
  rw [selected]

theorem word_order (d : D) : L.word d = List.replicate (L.n d) true ++ [false] ++
    ((List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u))) ++
    ((L.paths d).flatMap (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j))) := by
  rw [word,header_exact,matrix_exact,paths_exact]

theorem registered (d : D) (G : SimpleGraph (Fin (L.n d))) (adj : ∀ u v,L.edge d u v=true ↔ G.Adj u v) :
    L.word d=OMA.S_mo_267038.encode G (L.paths d) := by
  classical
  have eq (u : Fin (L.n d)) : L.edge d u=(fun v => decide (G.Adj u v)) := by
    funext v; apply Bool.eq_iff_iff.mpr; simp [adj]
  rw [word_order,OMA.S_mo_267038.encode]
  simp only [eq,List.append_assoc]

end Layout
end PathExtension.GraphLayout

namespace PathExtension.GraphLayout.Layout
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

variable {D X : Type} [Fintype X] (L : Layout D) (e : D → List X)

/-- Each local query receives the original source and the chosen candidate indices.
It emits no bit for a skipped candidate. The common serializer handles all four
path labels, the complete adjacency matrix and the unary vertex count. -/
structure Queries where
  vertices : Unary e L.vbound
  requests : Unary e L.pbound
  header : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.header
  edge : TM2ComputableInPolyTime (BoundedRows.inner (BoundedRows.inner e L.vbound) L.afterV) id L.cell
  vertexLabel : ∀ j : Fin 4,TM2ComputableInPolyTime
    (BoundedRows.inner (BoundedRows.inner e L.pbound) L.afterP) id (L.label j)

noncomputable def writer (Q : L.Queries e) : TM2ComputableInPolyTime e id L.word := by
  let head := loop Q.vertices Q.header
  let delim := constant e [false]
  let vx : Unary (BoundedRows.inner e L.vbound) L.afterV := lift L.vbound Q.vertices
  let px : Unary (BoundedRows.inner e L.pbound) L.afterP := lift L.pbound Q.vertices
  let row : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.row := loop vx Q.edge
  let matrix := loop Q.vertices row
  let slot (i : Fin 4) : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id (L.oneLabel i) :=
    loop px (Q.vertexLabel i)
  let label : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id L.labels :=
    append (append (append (slot 0) (slot 1)) (slot 2)) (slot 3)
  let requests := loop Q.requests label
  exact append (append (append head delim) matrix) requests

/-- A concrete correctness condition for a polynomial-time machine producing the
*registered* path-graph encoding, with filtered vertex and request candidates. -/
noncomputable def registeredMachine (Q : L.Queries e) (G : (d : D) → SimpleGraph (Fin (L.n d)))
    (adj : ∀ d u v,L.edge d u v=true ↔ (G d).Adj u v) :
    TM2ComputableInPolyTime e id (fun d => OMA.S_mo_267038.encode (G d) (L.paths d)) :=
  uniform (L.writer e Q) (fun d => L.registered d (G d) (adj d))

end PathExtension.GraphLayout.Layout

namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps
def prefixSpec : Stream.Spec Bool Bool Unit where
  initial := true
  action active b := (if active && b then [()] else [],active && b)
  finish _ := []

theorem prefix_tail (xs : List Bool) : Stream.runFrom prefixSpec false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def identity {D X : Type} [Fintype X] (e : D → List X) : TM2ComputableInPolyTime e e id := by
  let M := Interop.reindex e (mapLetters (@id X))
  refine {M with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,List.map_id] using M.outputsFun d
end PathExtension.BoardAccess
namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform)
noncomputable def compose {C D E X Y Z : Type} {e : C → List X} {i : D → List Y} {o : E → List Z}
    {f : C → D} {h : D → E} (M : TM2ComputableInPolyTime e i f) (N : TM2ComputableInPolyTime i o h) :
    TM2ComputableInPolyTime e o (fun c => h (f c)) :=
  Classical.choice (WordProgram.composition M N)

noncomputable def chooseWord {C X Y : Type} [Fintype X] [Fintype Y] {e : C → List X} {p : C → Bool}
    {f g : C → List Y} (P : Test e p) (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun c => if p c then f c else g c) := by
  refine uniform (append (guarded P F) (guarded (notTest P) G)) (fun c => ?_)
  cases p c <;> simp
end PathExtension.RectGrid

namespace PathExtension.WordArrays
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform thenWord)

abbrev Pair := List Bool × List Bool
abbrev pairCode := OMA.S_mo_267038.encodePair

def halfSpec (want : Bool) : Stream.Spec Bool (Option Bool) Bool where
  initial := false
  action phase s := match s with
    | none => ([],true)
    | some b => (if phase=want then [b] else [],phase)
  finish _ := []

theorem half_prefix (want ph : Bool) (w : List Bool) (tail : List (Option Bool)) :
    Stream.runFrom (halfSpec want) ph (w.map some++tail)=
      (if ph=want then w else [])++Stream.runFrom (halfSpec want) ph tail := by
  induction w with
  | nil => simp
  | cons b w ih =>
    change (if ph=want then [b] else [])++Stream.runFrom (halfSpec want) ph (w.map some++tail)=_
    rw [ih]
    by_cases eq : ph=want <;> simp [eq]

theorem half_pair (want : Bool) (p : Pair) :
    Stream.run (halfSpec want) (Frame.separated p)=if want then p.1 else p.2 := by
  change Stream.runFrom (halfSpec want) false ((p.2.map some++[none])++p.1.map some)=_
  rw [List.append_assoc,half_prefix]
  change (if false=want then p.2 else [])++Stream.runFrom (halfSpec want) true (p.1.map some)=_
  have last := half_prefix want true p.1 []
  simp only [List.append_nil] at last
  rw [last]
  cases want <;> simp [Stream.runFrom,halfSpec]

noncomputable def half (want : Bool) : TM2ComputableInPolyTime pairCode id (fun p => if want then p.1 else p.2) := by
  let read := Interop.reindex Frame.separated (Stream.compiler (halfSpec want))
  exact uniform (RectGrid.compose Frame.ToSeparator.compiler read) (half_pair want)

noncomputable def first : TM2ComputableInPolyTime pairCode id (@Prod.fst (List Bool) (List Bool)) := half true
noncomputable def second : TM2ComputableInPolyTime pairCode id (@Prod.snd (List Bool) (List Bool)) := half false

noncomputable def makePair {D X : Type} [Fintype X] {e : D → List X} {f g : D → List Bool}
    (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e pairCode (fun d => (f d,g d)) := by
  let head := thenWord F (mapLetters (fun _ => true))
  let M := append (append (append head (constant e [false])) F) G
  let enc := uniform M (g:=fun d => pairCode (f d,g d)) (fun d => by
    change ((List.map _ (f d)++[false])++f d)++g d=_
    simp [pairCode,OMA.S_mo_267038.encodePair,List.append_assoc])
  exact {enc with outputsFun := enc.outputsFun}

def dimension (w : List Bool) := (w.takeWhile id).length

theorem dimension_run (w : List Bool) :
    Stream.runFrom BoardAccess.prefixSpec true w=ticks (dimension w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact BoardAccess.prefix_tail w
    | true => exact congrArg (()::·) ih

noncomputable def dimensionCode : Unary id dimension :=
  typed (uniform (Stream.compiler BoardAccess.prefixSpec) dimension_run)

def bit (w : List Bool) (i : ℕ) := w[i]?.getD false

def matrixPos (n u v : ℕ) := n+1+u*n+v
def matrixBit (w : List Bool) (n u v : ℕ) := bit w (matrixPos n u v)

def base (n : ℕ) := n+1+n*n
def requests (w : List Bool) (n : ℕ) := (w.length-base n)/(4*n)
def labelPos (n p j v : ℕ) := base n+(p*4+j)*n+v
def labelBit (w : List Bool) (n p j v : ℕ) := bit w (labelPos n p j v)
def chosen (w : List Bool) (n p j : ℕ) := RankSelect.nth (labelBit w n p j) n 0

noncomputable def matrixAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n u v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (U : Unary e u) (V : Unary e v) :
    Test e (fun d => matrixBit (w d) (n d) (u d) (v d)) :=
  WordLookup.bit W (add (add (succ N) (mul U N)) V)

noncomputable def startAt {D X : Type} [Fintype X] {e : D → List X} {n : D → ℕ} (N : Unary e n) :
    Unary e (fun d => base (n d)) := add (succ N) (mul N N)

noncomputable def requestCount {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) :
    Unary e (fun d => requests (w d) (n d)) :=
  div (sub (RectGrid.compose W (size id)) (startAt N)) (mul (constNat e 4) N)

noncomputable def labelAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n p j v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (P : Unary e p) (J : Unary e j) (V : Unary e v) :
    Test e (fun d => labelBit (w d) (n d) (p d) (j d) (v d)) :=
  WordLookup.bit W (add (add (startAt N) (mul (add (mul P (constNat e 4)) J) N)) V)

noncomputable def readLabel {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n p j : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (P : Unary e p) (J : Unary e j) :
    Unary e (fun d => chosen (w d) (n d) (p d) (j d)) := by
  let mask : RankSelect.Mask e (fun d => labelBit (w d) (n d) (p d) (j d)) :=
    {test := fun S V => labelAt (RectGrid.compose S W) (RectGrid.compose S N) (RectGrid.compose S P) (RectGrid.compose S J) V}
  exact RankSelect.selectMachine mask (BoardAccess.identity e) N (constNat e 0)

end PathExtension.WordArrays

namespace PathExtension.WordArrays
open OMA.S_mo_267038 (encode)
open PathTranscript (matrix bitLabel bitPath dissect code_length path_size matrix_length)
open WordProgram (uniform)

theorem read_block {A X : Type} (xs : List A) (code : A → List X) (n : ℕ) (len : ∀ a,(code a).length=n)
    (i : Fin xs.length) (j : Fin n) : (xs.flatMap code)[i.val*n+j.val]?=(code (xs.get i))[j.val]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · change (code a++xs.flatMap code)[0*n+j.val]?=_
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [len]; exact j.isLt)]
      rfl
    · change (code a++xs.flatMap code)[(k.val+1)*n+j.val]?=_
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),len]
      rw [show k.val*n+n+j.val-n=k.val*n+j.val by omega]
      exact ih k

theorem header_size (n : ℕ) (tail : List Bool) : dimension (List.replicate n true++false::tail)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change dimension (List.replicate n true++false::tail)+1=_
    rw [ih]

theorem dimension_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    dimension (encode G xs)=n := by rw [dissect]; exact header_size n _

theorem requests_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    requests (encode G xs) n=xs.length := by
  rw [requests,code_length]
  change ((n+1+n*n+xs.length*(4*n))-(n+1+n*n))/(4*n)=_
  rw [Nat.add_sub_cancel_left]
  cases n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs => exact Fin.elim0 (a 0)
  | succ n => exact Nat.mul_div_cancel _ (by omega)

theorem skip_prefix {A : Type} (s t : List A) (j : ℕ) :
    (s++t)[s.length+j]?=t[j]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem matrix_array {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (matrix G)[u.val*n+v.val]?=some (decide (G.Adj u v)) := by
  classical
  let f (i : Fin n) := (List.finRange n).map fun j => decide (G.Adj i j)
  let a : Fin (List.finRange n).length := ⟨u.val,by simp⟩
  have ma : matrix G=(List.finRange n).flatMap f := by
    unfold matrix
    congr 1
    funext i
    unfold f
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp
  have eq : (List.finRange n).get a=u := by apply Fin.ext; simp [a]
  rw [ma,show u.val=a.val from rfl,read_block _ f n (by simp [f]) a v,eq]
  simp [f]

theorem matrix_encoded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xs : List (Fin 4 → Fin n)) (u v : Fin n) :
    matrixBit (encode G xs) n u.val v.val=decide (G.Adj u v) := by
  rw [matrixBit,bit,dissect]
  let pre := List.replicate n true++[false]
  have h : pre.length=n+1 := by simp [pre]
  change (((List.replicate n true)++false::(_++_))[n+1+u.val*n+v.val]?).getD false=_
  rw [←List.singleton_append (x:=false),←List.append_assoc]
  change ((pre++(matrix G++xs.flatMap bitPath))[n+1+u.val*n+v.val]?).getD false=_
  rw [show n+1+u.val*n+v.val=pre.length+(u.val*n+v.val) by omega,skip_prefix]
  have bound : u.val*n+v.val<(matrix G).length := by
    rw [matrix_length]
    have step := Nat.mul_le_mul_right n u.isLt
    rw [Nat.succ_mul] at step
    omega
  rw [List.getElem?_append_left bound,matrix_array]
  rfl

theorem path_array {n : ℕ} (a : Fin 4 → Fin n) (j : Fin 4) (v : Fin n) :
    (bitPath a)[j.val*n+v.val]?=some (decide (v=a j)) := by
  let q : Fin (List.finRange 4).length := ⟨j.val,by simp⟩
  have r := read_block (List.finRange 4) (fun k => bitLabel (a k)) n (by simp [bitLabel]) q v
  have eq : (List.finRange 4).get q=j := by apply Fin.ext; simp [q]
  rw [eq] at r
  change (bitPath a)[j.val*n+v.val]?=_ at r
  rw [r]; simp [bitLabel]

theorem label_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) (p : Fin xs.length) (j : Fin 4) (v : Fin n) :
    labelBit (encode G xs) n p.val j.val v.val=decide (v=xs.get p j) := by
  let pre := (List.replicate n true++[false])++matrix G
  have len : pre.length=base n := by simp [pre,base,matrix_length]; omega
  have word : encode G xs=pre++xs.flatMap bitPath := by rw [dissect]; simp [pre,List.append_assoc]
  rw [labelBit,bit,word]
  have pos : labelPos n p.val j.val v.val=pre.length+(p.val*(4*n)+(j.val*n+v.val)) := by rw [len,labelPos]; ring
  rw [pos,skip_prefix]
  have hv : j.val*n+v.val<4*n := by
    have h := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at h
    omega
  rw [read_block xs bitPath (4*n) path_size p ⟨_,hv⟩,path_array]
  rfl

theorem choose_index {p : ℕ → Bool} {n : ℕ} (i : Fin n) (unique : ∀ j : Fin n,p j.val=decide (j=i)) :
    RankSelect.nth p n 0=i.val := by
  have yes : p i.val=true := by simp [unique i]
  have before : (List.range i.val).filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have lt := List.mem_range.mp hj
    let q : Fin n := ⟨j,lt_trans lt i.isLt⟩
    have diff : q≠i := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
    simpa [q,diff] using unique q
  have rank : RankSelect.count p i.val=0 := by simp [RankSelect.count,RankSelect.indices,before]
  have h := RankSelect.rank_hit i.isLt yes
  rw [rank] at h
  simp [RankSelect.nth,h]

theorem chosen_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) (p : Fin xs.length) (j : Fin 4) :
    chosen (encode G xs) n p.val j.val=(xs.get p j).val :=
  choose_index _ (label_encoded G xs p j)

end PathExtension.WordArrays

namespace PathExtension.GraphView
open Turing BoundedRows WordOps UnaryOps WordArrays GraphLayout
open WordProgram (uniform)
open OMA.S_mo_267038 (encode)

def adj (w : List Bool) (n u v : ℕ) : Bool :=
  !decide (u=v) && (matrixBit w n u v || matrixBit w n v u)

def graphAt (w : List Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => matrixBit w n u.val v.val=true)

instance (w : List Bool) (n : ℕ) : DecidableRel (graphAt w n).Adj := by
  unfold graphAt
  infer_instance

theorem adj_correct (w : List Bool) (n : ℕ) (u v : Fin n) :
    adj w n u.val v.val=true ↔ (graphAt w n).Adj u v := by
  simp [adj,graphAt,SimpleGraph.fromRel_adj,Fin.ext_iff]

theorem graph_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) : graphAt (encode G xs) n=G := by
  classical
  ext u v
  rw [←adj_correct,adj,matrix_encoded,matrix_encoded]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq,←Fin.ext_iff]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,fun h => ⟨h.ne,Or.inl h⟩⟩

theorem chosen_lt (w : List Bool) (n p j : ℕ) (hn : 0<n) : chosen w n p j<n := by
  unfold chosen RankSelect.nth
  cases h : (RankSelect.indices (labelBit w n p j) n)[0]? with
  | none => exact hn
  | some q => exact (RankSelect.lookup_iff.mp h).1

def pathAt (w : List Bool) (n : ℕ) (p : Fin (requests w n)) (j : Fin 4) : Fin n :=
  ⟨chosen w n p.val j.val,chosen_lt w n p.val j.val (by
    by_contra! h
    have zero : n=0 := by omega
    subst n
    have := p.isLt
    simp [requests] at this)⟩

def pathsAt (w : List Bool) (n : ℕ) := (List.finRange (requests w n)).map (pathAt w n)

theorem paths_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    pathsAt (encode G xs) n=xs := by
  apply List.ext_getElem
  · simp [pathsAt,requests_encoded]
  · intro i _ hi
    funext j
    apply Fin.ext
    unfold pathsAt
    erw [List.getElem_map,List.getElem_finRange]
    exact chosen_encoded G xs ⟨i,hi⟩ j

def order (d : Pair) := dimension d.1
def countPaths (d : Pair) := requests d.2 (order d)
noncomputable def repr (d : Pair) := encode (graphAt d.1 (order d)) (pathsAt d.2 (order d))

def layout : Layout Pair where
  n := order
  vbound := order
  pbound := countPaths
  vertex _ i := some i
  vertex_order _ := by simp
  path d i := some (pathAt d.2 (order d) i)
  edge d u v := adj d.1 (order d) u.val v.val

noncomputable def orderAt {D X : Type} {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) : Unary e (fun d => order (s d)) :=
  RectGrid.compose (f:=fun d => (s d).1) (h:=dimension) (RectGrid.compose S first) dimensionCode

noncomputable def countAt {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) : Unary e (fun d => countPaths (s d)) :=
  requestCount (RectGrid.compose S second) (orderAt S)

noncomputable def adjAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n u v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (U : Unary e u) (V : Unary e v) :
    Test e (fun d => adj (w d) (n d) (u d) (v d)) :=
  andTest (notTest (eqNat U V)) (orTest (matrixAt W N U V) (matrixAt W N V U))

theorem label_decisions {n : ℕ} (a b : Fin n) :
    decide (a.val=b.val)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

noncomputable def queries : layout.Queries pairCode where
  vertices := orderAt (BoardAccess.identity pairCode)
  requests := countAt (BoardAccess.identity pairCode)
  header := constant (BoundedRows.inner pairCode order) [true]
  edge := by
    let fst := outer pairCode order
    let s := lift layout.afterV fst
    let u := lift layout.afterV (counter pairCode order)
    let v := counter (BoundedRows.inner pairCode order) layout.afterV
    exact adjAt (RectGrid.compose s first) (orderAt s) u v
  vertexLabel j := by
    let fst := outer pairCode countPaths
    let s := lift layout.afterP fst
    let u := lift layout.afterP (counter pairCode countPaths)
    let v := counter (BoundedRows.inner pairCode countPaths) layout.afterP
    let pos := readLabel (RectGrid.compose s second) (orderAt s) u (constNat _ j.val)
    refine uniform (eqNat v pos) (fun d => ?_)
    simp only [GraphLayout.Layout.label,layout,Option.elim_some]
    exact congrArg List.singleton (label_decisions (n:=order d.1.1) d.2 (pathAt d.1.1.2 (order d.1.1) d.1.2 j))


noncomputable def render : TM2ComputableInPolyTime pairCode id repr := by
  let M := layout.registeredMachine pairCode queries (fun d => graphAt d.1 (order d)) (fun d => adj_correct d.1 (order d))
  refine uniform M (fun d => ?_)
  apply congrArg (encode (graphAt d.1 (order d)))
  change (List.finRange (countPaths d)).filterMap (fun p => some (pathAt d.2 (order d) p))=_
  rw [List.filterMap_eq_map']
  rfl

theorem prescribed_repr {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    repr (encode G xs,encode G ys)=encode G ys := by
  change encode (graphAt (encode G xs) (dimension (encode G xs))) (pathsAt (encode G ys) (dimension (encode G xs)))=_
  rw [dimension_encoded,graph_encoded,paths_encoded]

end PathExtension.GraphView

namespace PathExtension.FiniteTests
open Turing WordOps BoundedRows
open WordProgram (uniform)
noncomputable section
open Classical in
abbrev Check {D X : Type} (e : D → List X) (p : D → Prop) := Test e (fun d => decide (p d))

def ofTest {D X : Type} {e : D → List X} {p : D → Prop} {b : D → Bool}
    (B : Test e b) (truth : ∀ d,b d=true ↔ p d) : Check e p := by
  classical
  refine uniform B (fun d => congrArg List.singleton ?_)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using truth d

def both {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d ∧ q d) := ofTest (andTest P Q) (fun d => by simp)

def either {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d ∨ q d) := ofTest (orTest P Q) (fun d => by simp)

def neg {D X : Type} {e : D → List X} {p : D → Prop} (P : Check e p) :
    Check e (fun d => ¬p d) := ofTest (notTest P) (fun d => by simp)

def implies {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d → q d) := ofTest (orTest (notTest P) Q) (fun d => by classical simp [imp_iff_not_or])

def someN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Prop}
    (B : Unary e b) (P : Check (BoundedRows.inner e b) p) : Check e (fun d => ∃ i : Fin (b d),p ⟨d,i⟩) :=
  ofTest (UnaryOps.existsN B P) (fun d => by simp [List.any_eq_true])

def everyN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Prop}
    (B : Unary e b) (P : Check (BoundedRows.inner e b) p) : Check e (fun d => ∀ i : Fin (b d),p ⟨d,i⟩) :=
  ofTest (neg (someN B (neg P))) (fun d => by classical simp)

def eqNat {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Check e (fun d => f d=g d) := ofTest (UnaryOps.eqNat F G) (fun _ => by simp)

def relabel {D X : Type} {e : D → List X} {p q : D → Prop} (P : Check e p) (equiv : ∀ d,p d ↔ q d) :
    Check e q := ofTest P (fun d => by simpa only [decide_eq_true_eq] using equiv d)

end
end PathExtension.FiniteTests

namespace PathExtension.PathTests
open Turing BoundedRows WordOps FiniteTests
open OMA.S_mo_267038 (pathEdges IsPath)

noncomputable def allList {D X A : Type} [Fintype X] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) (xs : List A) : Check e (fun d => ∀ a∈xs,p a d) := by
  induction xs with
  | nil => exact ofTest (constant e [true]) (fun _ => by simp)
  | cons a xs ih => exact relabel (both (P a) ih) (fun d => by simp)

noncomputable def allFixed {D X A : Type} [Fintype X] [Fintype A] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) : Check e (fun d => ∀ a,p a d) := by
  classical
  exact relabel (allList P (Finset.univ : Finset A).toList) (fun d => by simp)

noncomputable def someFixed {D X A : Type} [Fintype X] [Fintype A] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) : Check e (fun d => ∃ a,p a d) := by
  classical
  exact relabel (neg (allFixed (fun a => neg (P a)))) (fun d => by simp)

def edgeSet {A : Type} [DecidableEq A] (a : Fin 4 → A) : Finset (Sym2 A) :=
  {s(a 0,a 1),s(a 1,a 2),s(a 2,a 3)}

def segment {A : Type} (a : Fin 4 → A) (j : Fin 3) := s(a j.castSucc,a j.succ)

theorem member_iff {A : Type} [DecidableEq A] (a : Fin 4 → A) (z : Sym2 A) :
    z∈edgeSet a ↔ ∃ j : Fin 3,z=segment a j := by
  simp [edgeSet,Fin.exists_fin_succ,segment]

theorem covers_iff {A : Type} [DecidableEq A] (a : Fin 4 → A) (u v : A) :
    s(u,v)∈edgeSet a ↔ ∃ j : Fin 3,(u=a j.castSucc ∧ v=a j.succ) ∨ (u=a j.succ ∧ v=a j.castSucc) := by
  rw [member_iff]
  apply exists_congr
  intro j
  exact Sym2.eq_iff

theorem subset_iff {A : Type} [DecidableEq A] (a b : Fin 4 → A) :
    edgeSet a⊆edgeSet b ↔ ∀ j : Fin 3,segment a j∈edgeSet b := by
  constructor
  · intro h j; exact h ((member_iff a _).mpr ⟨j,rfl⟩)
  · intro h z hz; obtain ⟨j,rfl⟩ := (member_iff a _).mp hz; exact h j

abbrev Access {D X : Type} (e : D → List X) (a : D → Fin 4 → ℕ) := ∀ j, Unary e (fun d => a d j)

noncomputable def covers {D X : Type} [Fintype X] {e : D → List X} {a : D → Fin 4 → ℕ} {u v : D → ℕ}
    (A : Access e a) (U : Unary e u) (V : Unary e v) :
    Check e (fun d => s(u d,v d)∈edgeSet (a d)) := by
  let test (j : Fin 3) := either (both (eqNat U (A j.castSucc)) (eqNat V (A j.succ)))
    (both (eqNat U (A j.succ)) (eqNat V (A j.castSucc)))
  exact relabel (someFixed test) (fun d => (covers_iff ..).symm)

noncomputable def subset {D X : Type} [Fintype X] {e : D → List X} {a b : D → Fin 4 → ℕ}
    (A : Access e a) (B : Access e b) : Check e (fun d => edgeSet (a d)⊆edgeSet (b d)) :=
  relabel (allFixed (fun j : Fin 3 => covers B (A j.castSucc) (A j.succ))) (fun _ => (subset_iff ..).symm)

noncomputable def same {D X : Type} [Fintype X] {e : D → List X} {a b : D → Fin 4 → ℕ}
    (A : Access e a) (B : Access e b) : Check e (fun d => edgeSet (a d)=edgeSet (b d)) :=
  relabel (both (subset A B) (subset B A)) (fun _ => ⟨fun h => Finset.Subset.antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩)

def valid (adj : ℕ → ℕ → Bool) (a : Fin 4 → ℕ) :=
  Function.Injective a ∧ ∀ j : Fin 3,adj (a j.castSucc) (a j.succ)=true

noncomputable def validCode {D X : Type} [Fintype X] {e : D → List X} {a : D → Fin 4 → ℕ} {adj : D → ℕ → ℕ → Bool}
    (A : Access e a) (E : ∀ j : Fin 3, Test e (fun d => adj d (a d j.castSucc) (a d j.succ))) :
    Check e (fun d => valid (adj d) (a d)) := by
  let distinct (i j : Fin 4) := implies (eqNat (A i) (A j)) (ofTest (constant e [decide (i=j)]) (p:=fun _ => i=j) (fun _ => by simp))
  let injective := allFixed (fun i => allFixed (distinct i))
  exact both injective (allFixed (fun j => ofTest (E j) (fun _ => Iff.rfl)))

def numbers {n : ℕ} (a : Fin 4 → Fin n) := fun j => (a j).val

theorem typed_cover {n : ℕ} (a : Fin 4 → Fin n) (u v : Fin n) :
    s(u.val,v.val)∈edgeSet (numbers a) ↔ s(u,v)∈pathEdges a := by
  change _ ↔ s(u,v)∈edgeSet a
  simp only [covers_iff,numbers,←Fin.ext_iff]

theorem typed_same {n : ℕ} (a b : Fin 4 → Fin n) :
    edgeSet (numbers a)=edgeSet (numbers b) ↔ pathEdges a=pathEdges b := by
  change _ ↔ edgeSet a=edgeSet b
  have inc (x y : Fin 4 → Fin n) : edgeSet (numbers x)⊆edgeSet (numbers y) ↔ edgeSet x⊆edgeSet y := by
    rw [subset_iff,subset_iff]
    apply forall_congr'
    intro j
    exact typed_cover y (x j.castSucc) (x j.succ)
  constructor
  · intro h
    exact Finset.Subset.antisymm ((inc a b).mp h.le) ((inc b a).mp h.ge)
  · intro h
    exact Finset.Subset.antisymm ((inc a b).mpr h.le) ((inc b a).mpr h.ge)

theorem typed_valid {n : ℕ} (G : SimpleGraph (Fin n)) (ad : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,ad u.val v.val=true ↔ G.Adj u v) (a : Fin 4 → Fin n) :
    valid ad (numbers a) ↔ IsPath G a := by
  have inj : Function.Injective (numbers a) ↔ Function.Injective a := by
    change Function.Injective (Fin.val ∘ a) ↔ Function.Injective a
    exact Fin.val_injective.of_comp_iff a
  simp only [valid,inj,numbers,ok,IsPath]
  apply and_congr_right'
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ j; fin_cases j
    · exact h0
    · exact h1
    · exact h2

end PathExtension.PathTests

namespace PathExtension.IndexedTranscript
open OMA.S_mo_267038 (pathEdges IsPath)
open Finset

def indexed {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) : Prop :=
  (∀ i : Fin xs.length,IsPath G (xs.get i) ∧ ∃ j : Fin ys.length,pathEdges (ys.get j)=pathEdges (xs.get i)) ∧
  (∀ j : Fin ys.length,IsPath G (ys.get j)) ∧
  ∀ u v : Fin n,G.Adj u v → ∃ j : Fin ys.length,
    s(u,v)∈pathEdges (ys.get j) ∧ ∀ k : Fin ys.length,s(u,v)∈pathEdges (ys.get k) → pathEdges (ys.get k)=pathEdges (ys.get j)

theorem member {n : ℕ} (ys : List (Fin 4 → Fin n)) (P : Finset (Sym2 (Fin n))) :
    P∈ys.toFinset.image pathEdges ↔ ∃ j : Fin ys.length,pathEdges (ys.get j)=P := by
  classical
  simp only [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨p,hp,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨j,eq⟩
  · rintro ⟨j,h⟩; exact ⟨_,ys.get_mem j,h⟩

theorem exact_transcript {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    indexed G xs ys ↔ PathTranscript.transcript G xs ys := by
  classical
  constructor
  · rintro ⟨ask,paths,cover⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨(ask i).1,(member ys _).mpr (ask i).2⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact paths i
    · intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro edge
        obtain ⟨j,h,unique⟩ := cover u v edge
        refine ⟨_,⟨(member ys _).mpr ⟨j,rfl⟩,h⟩,?_⟩
        rintro P ⟨hp,he⟩
        obtain ⟨k,rfl⟩ := (member ys P).mp hp
        exact unique k he
  · rintro ⟨ask,paths,cover⟩
    refine ⟨fun i => ⟨(ask _ (xs.get_mem i)).1,(member ys _).mp (ask _ (xs.get_mem i)).2⟩,
      fun j => paths _ (ys.get_mem j),?_⟩
    intro u v edge
    obtain ⟨P,⟨hp,he⟩,unique⟩ := cover s(u,v) edge
    obtain ⟨j,rfl⟩ := (member ys P).mp hp
    exact ⟨j,he,fun k hk => unique _ ⟨(member ys _).mpr ⟨k,rfl⟩,hk⟩⟩

end PathExtension.IndexedTranscript

namespace PathExtension.PathQueries
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView PathTests FiniteTests
open OMA.S_mo_267038 (encode)

def source (d : Pair) (parts : Bool) := if parts then d.2 else d.1
def count (d : Pair) (parts : Bool) := requests (source d parts) (order d)
def atPath (d : Pair) (parts : Bool) (p : ℕ) (j : Fin 4) := chosen (source d parts) (order d) p j.val
def adjacent (d : Pair) := adj d.1 (order d)

def conditions (n x y : ℕ) (E : ℕ → ℕ → Bool) (A : Fin x → Fin 4 → ℕ) (B : Fin y → Fin 4 → ℕ) :=
  (∀ i,PathTests.valid E (A i) ∧ ∃ j,edgeSet (B j)=edgeSet (A i)) ∧
  (∀ j,PathTests.valid E (B j)) ∧
  ∀ u v : Fin n,E u.val v.val=true → ∃ j,s(u.val,v.val)∈edgeSet (B j) ∧
    ∀ k,s(u.val,v.val)∈edgeSet (B k) → edgeSet (B k)=edgeSet (B j)

def good (d : Pair) := conditions (order d) (count d false) (count d true) (adjacent d)
  (fun i => atPath d false i.val) (fun i => atPath d true i.val)

theorem typed_conditions {n : ℕ} (G : SimpleGraph (Fin n)) (E : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,E u.val v.val=true ↔ G.Adj u v) (xs ys : List (Fin 4 → Fin n)) :
    conditions n xs.length ys.length E (fun i => numbers (xs.get i)) (fun i => numbers (ys.get i)) ↔
      PathTranscript.transcript G xs ys := by
  rw [←IndexedTranscript.exact_transcript]
  simp only [conditions,IndexedTranscript.indexed,typed_valid G E ok,typed_same,typed_cover,ok]

theorem good_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    good (encode G xs,encode G ys) ↔ PathTranscript.transcript G xs ys := by
  let x := encode G xs
  let y := encode G ys
  have orderEq : order (x,y)=n := dimension_encoded G xs
  have countX : count (x,y) false=xs.length := by change requests x (order (x,y))=_; rw [orderEq,requests_encoded]
  have countY : count (x,y) true=ys.length := by change requests y (order (x,y))=_; rw [orderEq,requests_encoded]
  have ok (u v : Fin n) : adjacent (x,y) u.val v.val=true ↔ G.Adj u v := by
    change adj x (order (x,y)) u.val v.val=true ↔ _
    rw [orderEq,adj_correct,graph_encoded]
  change conditions (order (x,y)) (count (x,y) false) (count (x,y) true) _ _ _ ↔ _
  rw [orderEq,countX,countY]
  have a (i : Fin xs.length) : atPath (x,y) false i.val=numbers (xs.get i) := by
    funext j; change chosen x (order (x,y)) i.val j.val=_
    rw [orderEq]; exact chosen_encoded G xs i j
  have b (i : Fin ys.length) : atPath (x,y) true i.val=numbers (ys.get i) := by
    funext j; change chosen y (order (x,y)) i.val j.val=_
    rw [orderEq]; exact chosen_encoded G ys i j
  rw [funext a,funext b]
  exact typed_conditions G _ ok xs ys

noncomputable def word {D X : Type} {e : D → List X} {s : D → Pair} (S : TM2ComputableInPolyTime e pairCode s)
    (b : Bool) : TM2ComputableInPolyTime e id (fun d => source (s d) b) := by
  cases b
  · exact RectGrid.compose (f:=s) (h:=Prod.fst) S first
  · exact RectGrid.compose (f:=s) (h:=Prod.snd) S second

noncomputable def numAt {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) : Unary e (fun d => count (s d) b) :=
  requestCount (word S b) (orderAt S)

noncomputable def pathAccess {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) (P : Unary e p) : Access e (fun d => atPath (s d) b (p d)) :=
  fun j => readLabel (word S b) (orderAt S) P (constNat e j.val)

noncomputable def route {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) (P : Unary e p) :
    Check e (fun d => PathTests.valid (adjacent (s d)) (atPath (s d) b (p d))) := by
  let A := pathAccess S b P
  exact validCode A (fun j => adjAt (word S false) (orderAt S) (A j.castSucc) (A j.succ))

noncomputable def asked {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (P : Unary e p) :
    Check e (fun d => PathTests.valid (adjacent (s d)) (atPath (s d) false (p d)) ∧ ∃ j : Fin (count (s d) true),
      edgeSet (atPath (s d) true j.val)=edgeSet (atPath (s d) false (p d))) := by
  let b := fun d => count (s d) true
  let root := lift b S
  let matchPath := same (pathAccess root true (counter e b)) (pathAccess root false (lift b P))
  exact both (route S false P) (someN (numAt S true) matchPath)

end PathExtension.PathQueries

namespace PathExtension.PathQueries
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView PathTests FiniteTests

noncomputable def coversEdge {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {u v : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (U : Unary e u) (V : Unary e v) :
    Check e (fun d => ∃ j : Fin (count (s d) true),s(u d,v d)∈edgeSet (atPath (s d) true j.val) ∧
      ∀ k : Fin (count (s d) true),s(u d,v d)∈edgeSet (atPath (s d) true k.val) →
        edgeSet (atPath (s d) true k.val)=edgeSet (atPath (s d) true j.val)) := by
  let b := fun d => count (s d) true
  let bb := fun q : Ix b => b q.1
  let n := numAt S true
  let one := lift b S
  let i := counter e b
  let two := lift bb one
  let j := counter (BoundedRows.inner e b) bb
  let r := pathAccess one true i
  let r' := pathAccess two true (lift bb i)
  let t := pathAccess two true j
  let inside := covers r (lift b U) (lift b V)
  let other := covers t (lift bb (lift b U)) (lift bb (lift b V))
  let agrees := same t r'
  exact someN n (both inside (everyN (lift b n) (implies other agrees)))

noncomputable def coverage : Check pairCode good := by
  let S := BoardAccess.identity pairCode
  let b := fun d => count d false
  let p := fun d => count d true
  let left := everyN (numAt S false) (asked (outer pairCode b) (counter pairCode b))
  let paths := everyN (numAt S true) (route (outer pairCode p) true (counter pairCode p))
  let n := orderAt S
  let n' := fun q : Ix order => order q.1
  let one := outer pairCode order
  let two := lift n' one
  let u := lift n' (counter pairCode order)
  let v := counter (BoundedRows.inner pairCode order) n'
  let edge := adjAt (word two false) (orderAt two) u v
  let cover := implies (ofTest edge (fun _ => Iff.rfl)) (coversEdge two u v)
  exact both left (both paths (everyN n (everyN (lift order n) cover)))

def degree (d : Pair) (u : ℕ) := (List.finRange (order d)).countP (fun v => adjacent d u v.val)
def cubicCondition (d : Pair) := ∀ u : Fin (order d),degree d u.val=3

noncomputable def cubicCode : Check pairCode cubicCondition := by
  let S := BoardAccess.identity pairCode
  let n := orderAt S
  let n' := fun q : Ix order => order q.1
  let two := lift n' (outer pairCode order)
  let u := lift n' (counter pairCode order)
  let v := counter (BoundedRows.inner pairCode order) n'
  let has := adjAt (word two false) (orderAt two) u v
  let number := UnaryOps.count (lift order n) has
  exact everyN n (FiniteTests.eqNat number (constNat _ 3))

theorem degree_card {n : ℕ} (G : SimpleGraph (Fin n)) (E : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,E u.val v.val=true ↔ G.Adj u v) (u : Fin n) :
    (List.finRange n).countP (fun v => E u.val v.val)=(G.neighborSet u).ncard := by
  classical
  let xs := (List.finRange n).filter (fun v => E u.val v.val)
  have same : xs.toFinset=G.neighborFinset u := by ext v; simp [xs,ok]
  have nd : xs.Nodup := (List.nodup_finRange n).filter _
  rw [List.countP_eq_length_filter]
  change xs.length=_
  rw [←List.toFinset_card_of_nodup nd,same]
  have coe : G.neighborSet u=↑(G.neighborFinset u) := by ext; simp
  exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard coe.symm)

theorem cubic_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    cubicCondition (OMA.S_mo_267038.encode G xs,OMA.S_mo_267038.encode G ys) ↔
    ∀ u,(G.neighborSet u).ncard=3 := by
  let x := OMA.S_mo_267038.encode G xs
  change (∀ u : Fin (dimension x),(List.finRange (dimension x)).countP (fun v => adj x (dimension x) u.val v.val)=3) ↔ _
  rw [dimension_encoded]
  have ok (u v : Fin n) : adj x n u.val v.val=true ↔ G.Adj u v := by
    rw [adj_correct,graph_encoded]
  simp only [degree_card G _ ok]

end PathExtension.PathQueries

namespace PathExtension.GraphLayer
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform thenWord substitute)

/-- A graph accessed by its order, a distinguished vertex and a local adjacency query.
The transition also works for directed graphs. -/
structure Network (D : Type) where
  n : D → ℕ
  target : D → ℕ
  edge : D → ℕ → ℕ → Bool

structure Network.Code {D X : Type} (G : Network D) (e : D → List X) where
  order : Unary e G.n
  target : Unary e G.target
  edge : ∀ {C A : Type} [Fintype A] {enc : C → List A} {s : C → D} {u v : C → ℕ},
    TM2ComputableInPolyTime enc e s → Unary enc u → Unary enc v → Test enc (fun d => G.edge (s d) (u d) (v d))

abbrev State {D : Type} (G : Network D) := (d : D) × (Fin (G.n d) → Bool)

def bits {D : Type} (G : Network D) (s : State G) := (List.finRange (G.n s.1)).map s.2
def stateCode {D X : Type} (G : Network D) (e : D → List X) (s : State G) : List (X ⊕ Bool) :=
  (e s.1).map Sum.inl++(bits G s).map Sum.inr

def initial {D : Type} (G : Network D) (d : D) : State G := ⟨d,fun i => decide (i.val=G.target d)⟩
def next {D : Type} (G : Network D) (s : State G) : State G :=
  ⟨s.1,fun i => s.2 i || (List.finRange (G.n s.1)).any (fun j => s.2 j && G.edge s.1 i.val j.val)⟩

theorem fixed_space {D X : Type} (G : Network D) (e : D → List X) (s : State G) :
    (stateCode G e (next G s)).length=(stateCode G e s).length := by simp [stateCode,bits,next]

def leftLetter {X : Type} : X ⊕ Bool → List X | .inl x => [x] | .inr _ => []
def rightLetter {X : Type} : X ⊕ Bool → List Bool | .inl _ => [] | .inr b => [b]

theorem left_read {X : Type} (xs : List X) (bs : List Bool) :
    (xs.map Sum.inl++bs.map Sum.inr).flatMap leftLetter=xs := by
  simp only [List.flatMap_append,List.flatMap_map]
  have ones : xs.flatMap (fun x => leftLetter (Sum.inl x))=xs := by induction xs <;> simp_all [leftLetter]
  have zero : bs.flatMap (fun b => @leftLetter X (Sum.inr b))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  rw [ones,zero,List.append_nil]

theorem right_read {X : Type} (xs : List X) (bs : List Bool) :
    (xs.map Sum.inl++bs.map Sum.inr).flatMap rightLetter=bs := by
  simp only [List.flatMap_append,List.flatMap_map]
  have zero : xs.flatMap (fun x => rightLetter (Sum.inl x))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  have ones : bs.flatMap (fun b => @rightLetter X (Sum.inr b))=bs := by induction bs <;> simp_all [rightLetter]
  rw [zero,ones,List.nil_append]

noncomputable def context {D X : Type} [Fintype X] (G : Network D) (e : D → List X) :
    TM2ComputableInPolyTime (stateCode G e) e Sigma.fst := by
  let raw := uniform (Interop.reindex (stateCode G e) (substitute (@leftLetter X))) (fun s => left_read (e s.1) (bits G s))
  exact {raw with outputsFun := raw.outputsFun}

noncomputable def values {D X : Type} [Fintype X] (G : Network D) (e : D → List X) :
    TM2ComputableInPolyTime (stateCode G e) id (bits G) :=
  uniform (Interop.reindex (stateCode G e) (substitute (@rightLetter X))) (fun s => right_read (e s.1) (bits G s))

noncomputable def joinState {C D X A : Type} [Fintype X] [Fintype A] {G : Network D} {e : D → List X}
    {enc : C → List A} {s : C → State G} (S : TM2ComputableInPolyTime enc e (fun c => (s c).1))
    (V : TM2ComputableInPolyTime enc id (fun c => bits G (s c))) :
    TM2ComputableInPolyTime enc (stateCode G e) s := by
  let raw : TM2ComputableInPolyTime enc id (fun c => e (s c).1) := {S with outputsFun := S.outputsFun}
  let M := append (thenWord raw (mapLetters (Sum.inl : X → X ⊕ Bool))) (thenWord V (mapLetters (Sum.inr : Bool → X ⊕ Bool)))
  exact {M with outputsFun := M.outputsFun}

theorem bit_at {D : Type} (G : Network D) (s : State G) (j : Fin (G.n s.1)) : WordArrays.bit (bits G s) j.val=s.2 j := by
  simp [WordArrays.bit,bits]

theorem mapped {n : ℕ} (f : Fin n → Bool) :
    (List.finRange n).flatMap (fun i => [f i])=(List.finRange n).map f := GraphLayout.Layout.singles _ _

noncomputable def initialCode {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime e (stateCode G e) (initial G) := by
  let v := eqNat (counter e G.n) (lift G.n C.target)
  let word := uniform (loop C.order v) (g:=fun d => bits G (initial G d)) (fun d => mapped _)
  exact joinState (s:=initial G) (BoardAccess.identity e) word

noncomputable def nextCode {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime (stateCode G e) (stateCode G e) (next G) := by
  let enc := stateCode G e
  let b := fun s : State G => G.n s.1
  let bb := fun i : Ix b => b i.1
  let bnd := RectGrid.compose (context G e) C.order
  let i := counter enc b
  let data := lift b (context G e)
  let prior := lift b (values G e)
  let j := counter (BoundedRows.inner enc b) bb
  let edge := C.edge (lift bb data) (lift bb i) j
  let reach := andTest (WordLookup.bit (lift bb prior) j) edge
  let any := existsN (lift b bnd) reach
  let value := orTest (WordLookup.bit prior i) any
  let precise := uniform value (g:=fun q : Ix b => [(next G q.1).2 q.2]) (fun q => by
    change [WordArrays.bit (bits G q.1) q.2.val || (List.finRange (b q.1)).any (fun j => WordArrays.bit (bits G q.1) j.val && G.edge q.1.1 q.2.val j.val)]=_
    simp only [bit_at]
    rfl)
  let word := uniform (loop bnd precise) (g:=fun d => bits G (next G d)) (fun d => mapped _)
  exact joinState (s:=next G) (context G e) word

end PathExtension.GraphLayer

namespace PathExtension.DepthSearch
open Turing BoundedRows WordOps UnaryOps GraphLayer
open WordProgram (uniform thenWord)

noncomputable def repeatState {D S X A : Type} [Fintype X] [Fintype A] [Inhabited A] {e : D → List X} {enc : S → List A}
    {s : D → S} {n : D → ℕ} {f : S → S} (S₁ : TM2ComputableInPolyTime e enc s) (N : Unary e n)
    (step : TM2ComputableInPolyTime enc enc f) (small : ∀ z,(enc (f z)).length≤(enc z).length) :
    TM2ComputableInPolyTime e enc (fun d => f^[n d] (s d)) := by
  let rawState : TM2ComputableInPolyTime e id (fun d => enc (s d)) := {S₁ with outputsFun := S₁.outputsFun}
  let word := thenWord rawState (mapLetters (@some A))
  let delims := thenWord (raw N) (mapLetters (fun _ : Unit => (none : Option A)))
  let both := uniform (append word delims) (g:=fun d => IterMachine.coding enc (s d,n d)) (fun d => by
    simp [IterMachine.coding,IterMachine.packed,ticks])
  let call : TM2ComputableInPolyTime e (IterMachine.coding enc) (fun d => (s d,n d)) := {both with outputsFun := both.outputsFun}
  let outer := IterMachine.compiler step small
  exact RectGrid.compose (f:=fun d => (s d,n d)) (h:=fun z => f^[z.2] z.1) call outer

def layer {D : Type} (G : Network D) (d : D) : ℕ → Fin (G.n d) → Bool
  | 0,i => decide (i.val=G.target d)
  | k+1,i => layer G d k i || (List.finRange (G.n d)).any (fun j => layer G d k j && G.edge d i.val j.val)

theorem iterated {D : Type} (G : Network D) (d : D) (k : ℕ) :
    (next G)^[k] (initial G d)=⟨d,layer G d k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

def fullBits {D : Type} (G : Network D) (d : D) := (List.finRange (G.n d)).map (layer G d (G.n d))

noncomputable def search {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime e id (fullBits G) := by
  letI : Inhabited (X ⊕ Bool) := ⟨Sum.inr false⟩
  let M := repeatState (initialCode C) C.order (nextCode C) (fun s => (fixed_space G e s).le)
  let word := RectGrid.compose M (values G e)
  refine uniform word (fun d => ?_)
  rw [iterated]
  rfl

theorem layer_ball {D : Type} (N : Network D) (d : D) (G : SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
    (t : Fin (N.n d)) (ht : N.target d=t.val) (adj : ∀ i j : Fin (N.n d),N.edge d i.val j.val=true ↔ G.Adj i j)
    (k : ℕ) (i : Fin (N.n d)) : layer N d k i=true ↔ i∈PathTranscript.ball G t k := by
  induction k generalizing i with
  | zero => simp [layer,PathTranscript.ball,ht,Fin.ext_iff]
  | succ k ih =>
    simp [layer,PathTranscript.ball,List.any_eq_true,ih,adj]

theorem search_reaches {D : Type} (N : Network D) (d : D) (G : SimpleGraph (Fin (N.n d))) [DecidableRel G.Adj]
    (s t : Fin (N.n d)) (ht : N.target d=t.val) (adj : ∀ i j : Fin (N.n d),N.edge d i.val j.val=true ↔ G.Adj i j) :
    WordArrays.bit (fullBits N d) s.val=true ↔ G.Reachable s t := by
  have atIndex : WordArrays.bit (fullBits N d) s.val=layer N d (N.n d) s := by
    simp [WordArrays.bit,fullBits]
  rw [atIndex]
  exact (layer_ball N d G t ht adj _ s).trans (PathTranscript.ball_reachable G t s)

end PathExtension.DepthSearch

namespace PathExtension.BridgeSearch
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView GraphLayer
open PathQueries (adjacent)

abbrev V := Ix order
def secondOrder (q : V) := order q.1
abbrev E := Ix secondOrder
abbrev vertexCode := BoundedRows.inner pairCode order
abbrev edgeCode := BoundedRows.inner vertexCode secondOrder

def left (q : E) := q.1.2.val
def right (q : E) := q.2.val
def kept (u v i j : ℕ) := !((decide (u=i) && decide (v=j)) || (decide (u=j) && decide (v=i)))

def net : Network E where
  n q := order q.1.1
  target := right
  edge q i j := adjacent q.1.1 i j && kept (left q) (right q) i j

noncomputable def root : TM2ComputableInPolyTime edgeCode pairCode (fun q : E => q.1.1) :=
  lift secondOrder (outer pairCode order)

noncomputable def leftCode : Unary edgeCode left := lift secondOrder (counter pairCode order)
noncomputable def rightCode : Unary edgeCode right := counter vertexCode secondOrder

noncomputable def networkCode : net.Code edgeCode where
  order := orderAt root
  target := rightCode
  edge {C A} _ {e s i j} S I J := by
    let base := RectGrid.compose S root
    let u := RectGrid.compose S leftCode
    let v := RectGrid.compose S rightCode
    let raw := adjAt (PathQueries.word base false) (orderAt base) I J
    let removed := orTest (andTest (eqNat u I) (eqNat v J)) (andTest (eqNat u J) (eqNat v I))
    exact andTest raw (notTest removed)

def test (p : Pair) := ∀ u : Fin (order p),∀ v : Fin (order p),adjacent p u.val v.val=true →
  WordArrays.bit (DepthSearch.fullBits net ⟨⟨p,u⟩,v⟩) u.val=true

noncomputable def check : FiniteTests.Check pairCode test := by
  let n := orderAt (BoardAccess.identity pairCode)
  let edge := adjAt (PathQueries.word root false) (orderAt root) leftCode rightCode
  let reached := WordLookup.bit (DepthSearch.search networkCode) leftCode
  let row := FiniteTests.implies (FiniteTests.ofTest edge (fun _ => Iff.rfl)) (FiniteTests.ofTest reached (fun _ => Iff.rfl))
  exact FiniteTests.everyN n (FiniteTests.everyN (lift order n) row)

theorem after_delete (p : Pair) (u v i j : Fin (order p)) :
    net.edge ⟨⟨p,u⟩,v⟩ i.val j.val=true ↔ (PathTranscript.deleteOne (graphAt p.1 (order p)) u v).Adj i j := by
  change (adj p.1 (order p) i.val j.val && kept u.val v.val i.val j.val)=true ↔ _
  simp only [Bool.and_eq_true,adj_correct,kept,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
    PathTranscript.deleteOne,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,Fin.ext_iff]
  by_cases h₁ : u.val=i.val <;> by_cases h₂ : v.val=j.val <;> by_cases h₃ : u.val=j.val <;> by_cases h₄ : v.val=i.val <;>
    simp_all [eq_comm]

theorem test_exact (p : Pair) : test p ↔ ∀ h∈(graphAt p.1 (order p)).edgeSet,¬(graphAt p.1 (order p)).IsBridge h := by
  classical
  let G := graphAt p.1 (order p)
  rw [←PathTranscript.bridge_correct G,PathTranscript.bridgeFree,decide_eq_true_eq]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  change (adj p.1 (order p) u.val v.val=true → _) ↔ _
  rw [adj_correct]
  apply imp_congr_right
  intro _
  rw [PathTranscript.ball_reachable]
  exact DepthSearch.search_reaches net ⟨⟨p,u⟩,v⟩ (PathTranscript.deleteOne G u v) u v rfl (after_delete p u v)

end PathExtension.BridgeSearch

namespace PathExtension.PathMembership
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView
open FiniteTests PathQueries
open OMA.S_mo_267038 (encode Recognition InNP NPHard PolyTime)
open WordProgram (uniform)

def checks (p : Pair) := (GraphView.repr (p.1,p.1)=p.1 ∧ GraphView.repr p=p.2) ∧ cubicCondition p ∧ BridgeSearch.test p ∧ good p

noncomputable def checkMachine : Check pairCode checks := by
  let sameInput := makePair first first
  let x := RectGrid.compose sameInput render
  let xOK := ofTest (p:=fun p : Pair => GraphView.repr (p.1,p.1)=p.1) (listEq x first) (fun _ => by simp)
  let wOK := ofTest (p:=fun p : Pair => GraphView.repr p=p.2) (listEq render second) (fun _ => by simp)
  exact both (both xOK wOK) (both cubicCode (both BridgeSearch.check coverage))

theorem bridge_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    BridgeSearch.test (encode G xs,encode G ys) ↔ ∀ e∈G.edgeSet,¬G.IsBridge e := by
  rw [BridgeSearch.test_exact]
  change (∀ e∈(graphAt (encode G xs) (dimension (encode G xs))).edgeSet,
    ¬(graphAt (encode G xs) (dimension (encode G xs))).IsBridge e) ↔ _
  rw [dimension_encoded,graph_encoded]

theorem checks_exact (p : Pair) : checks p ↔ PathTranscript.witness p.1 p.2 := by
  obtain ⟨x,w⟩ := p
  constructor
  · rintro ⟨⟨hx,hw⟩,degree,bridges,parts⟩
    let n := dimension x
    let G := graphAt x n
    let xs := pathsAt x n
    let ys := pathsAt w n
    change encode G xs=x at hx
    change encode G ys=w at hw
    have cub := cubic_encoded G xs ys
    have free := bridge_encoded G xs ys
    have partition := good_encoded G xs ys
    rw [hx,hw] at cub free partition
    exact ⟨n,G,xs,ys,hx,hw,cub.mp degree,free.mp bridges,partition.mp parts⟩
  · rintro ⟨n,G,xs,ys,rfl,rfl,deg,bridges,parts⟩
    exact ⟨⟨prescribed_repr G xs xs,prescribed_repr G xs ys⟩,
      (cubic_encoded G xs ys).mpr deg,(bridge_encoded G xs ys).mpr bridges,(good_encoded G xs ys).mpr parts⟩

/-- An explicit polynomial-time machine for the registered executable verifier on every
pair of raw binary words, with its original treatment of repeated or reversed paths. -/
noncomputable def verifierMachine : TM2ComputableInPolyTime pairCode id (fun p => [PathTranscript.verifier p.1 p.2]) := by
  classical
  refine uniform checkMachine (fun p => congrArg List.singleton ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,checks_exact,PathTranscript.verifier_exact]

theorem verifier_poly : PolyTime pairCode (fun b : Bool => [b]) (fun p => PathTranscript.verifier p.1 p.2) := by
  let M := verifierMachine
  apply FiniteAlphabet.poly_iff.mpr
  exact ⟨{M with outputsFun := M.outputsFun}⟩

theorem registered_membership : OMA.R_mo_267038_R2.H1 :=
  ⟨_,verifier_poly,PathTranscript.verifier_exact⟩

end PathExtension.PathMembership

theorem OMA.solution : OMA.R_mo_267038_R2.H1 := PathExtension.PathMembership.registered_membership
