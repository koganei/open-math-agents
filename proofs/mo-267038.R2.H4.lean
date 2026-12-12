import OMAReductions.R_mo_267038_R2
import Mathlib

/-! Each path part chooses a distinct ordered edge of the input. This bounds the full path
transcript and gives the complete NP witness argument independently of the verifier implementation. -/
namespace PathExtension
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
end PathExtension


namespace PathExtension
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

theorem transcript_exists {n} {G : SimpleGraph (Fin n)} {xs : List (Fin 4 → Fin n)}
    (h : Extends G xs) : ∃ ys,ys.length≤n*n ∧ transcript G xs ys := by
  classical
  obtain ⟨parts,req,path,cover⟩ := h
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
  let key (P : parts) := (rep P 0,rep P 1)
  have keyed : Function.Injective key := by
    intro P Q eq
    have eP : s(rep P 0,rep P 1)∈G.edgeSet := (spec P).1.2.1
    have contain (T : parts) : s(rep T 0,rep T 1)∈T.val := by rw [(spec T).2]; simp [pathEdges]
    have wires : s(rep P 0,rep P 1)=s(rep Q 0,rep Q 1) := congrArg (fun x : Fin n×Fin n => s(x.1,x.2)) eq
    exact Subtype.ext ((cover _ eP).unique ⟨P.prop,contain P⟩ ⟨Q.prop,wires ▸ contain Q⟩)
  have bound := Fintype.card_le_of_injective _ keyed
  refine ⟨ys,by simpa [ys] using bound,?_⟩
  unfold transcript
  rw [images]
  refine ⟨req,?_,cover⟩
  intro a hm
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hm
  exact (spec T).1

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
end PathExtension


namespace PathExtension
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
end PathExtension

namespace PathExtension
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
end PathExtension

namespace PathExtension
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
end PathExtension

namespace PathExtension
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
end PathExtension

/-- The entire semantic obligation for H1 is discharged by the executable verifier. -/
theorem PathExtension.verifier_machine
    (cost : OMA.S_mo_267038.PolyTime OMA.S_mo_267038.encodePair (fun b => [b])
      (fun p => PathExtension.verifier p.1 p.2)) : OMA.R_mo_267038_R2.H1 :=
  ⟨_,cost,PathExtension.verifier_exact⟩

theorem OMA.solution : OMA.R_mo_267038_R2.H4 := PathExtension.short_witness
