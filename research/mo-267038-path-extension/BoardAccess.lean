import RankSelect
import ArrayLookup
import LayoutWriter
namespace PathExtension.BoardAccess
open Turing CLRS.Chapter34.Turing.PolyBuilder
open BoundedRows WordOps UnaryOps
open ThreeCNF.SharedNAE (uniform thenWord)

structure Data where
  n : ℕ
  table : Edge n → Symbol

def input (d : Data) := sourceWord d.table
def addr (d : Data) (i k : ℕ) := d.n+1+3*i+k
def field (d : Data) (i k : ℕ) := (input d)[addr d i k]?.getD false
def marked (d : Data) (i : ℕ) := field d i 1 || field d i 2

def prefixSpec : StatefulFlatMapSpec Bool Bool Unit where
  initial := true
  action active b := (if active && b then [()] else [],active && b)
  finish _ := []

theorem prefix_tail (xs : List Bool) : rewriteStatefulFlatMapFrom prefixSpec false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem prefix_run (n : ℕ) (xs : List Bool) :
    rewriteStatefulFlatMapFrom prefixSpec true (List.replicate n true++false::xs)=ticks n := by
  induction n with
  | zero => exact prefix_tail xs
  | succ n ih => rw [List.replicate_succ,List.cons_append]; exact congrArg (()::·) ih

noncomputable def dimension : Unary input Data.n := by
  apply typed
  refine uniform (Interop.reindex input (statefulFlatMap_computableInPolyTime prefixSpec)) (fun d => ?_)
  exact prefix_run _ _

noncomputable def identity {D X : Type} [Fintype X] (e : D → List X) : TM2ComputableInPolyTime e e id := by
  let M := Interop.reindex e (mapLetters (@id X))
  refine {M with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,List.map_id] using M.outputsFun d

noncomputable def dimAt {C A : Type} {e : C → List A} {s : C → Data} (S : TM2ComputableInPolyTime e input s) :
    Unary e (fun c => (s c).n) := by
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch S dimension
  exact Classical.choice both

noncomputable def fieldTest {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {i : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (k : ℕ) : Test e (fun c => field (s c) (i c) k) := by
  let W : TM2ComputableInPolyTime e id (fun c => input (s c)) := {S with outputsFun := S.outputsFun}
  let index := add (add (succ (dimAt S)) (mul (constNat e 3) I)) (constNat e k)
  exact WordLookup.bit W index

noncomputable def mask : RankSelect.Mask input marked where
  test S I := orTest (fieldTest S I 1) (fieldTest S I 2)

theorem get_block {A : Type} (xs : List A) (bits : A → List Bool) (len : ∀ a,(bits a).length=3)
    (i : Fin xs.length) (k : Fin 3) : (xs.flatMap bits)[3*i.val+k.val]?=(bits (xs.get i))[k.val]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (bits x++xs.flatMap bits)[3*0+k.val]?=_
      simp only [Nat.mul_zero,Nat.zero_add]
      exact List.getElem?_append_left (by rw [len]; exact k.isLt)
    · change (bits x++xs.flatMap bits)[3*(j.val+1)+k.val]?=_
      rw [List.getElem?_append_right (by rw [len]; omega),len]
      rw [show 3*(j.val+1)+k.val-3=3*j.val+k.val by omega]
      exact ih j

def edgeAt (d : Data) (i : Fin (d.n*d.n)) : Edge d.n := finProdFinEquiv.symm i

theorem pair_count (n : ℕ) : (pairs n).length=n*n := by simp [pairs]

theorem field_correct (d : Data) (i : Fin (d.n*d.n)) (k : Fin 3) :
    field d i.val k.val=((symbolBits (d.table (edgeAt d i)))[k.val]?).getD false := by
  unfold field input sourceWord addr
  have cut : (List.replicate d.n true).length≤d.n+1+3*i.val+k.val := by simp; omega
  rw [List.getElem?_append_right cut,List.length_replicate]
  rw [show d.n+1+3*i.val+k.val-d.n=(3*i.val+k.val)+1 by omega]
  change (((pairs d.n).flatMap (fun e => symbolBits (d.table e)))[3*i.val+k.val]?).getD false=_
  let j : Fin (pairs d.n).length := ⟨i.val,by rw [pair_count]; exact i.isLt⟩
  have eq := get_block (pairs d.n) (fun e => symbolBits (d.table e)) (fun e => symbol_length _) j k
  have data : (pairs d.n).get j=edgeAt d i := by simp [pairs,List.get_eq_getElem,j,edgeAt]
  rw [data] at eq
  exact congrArg (fun a : Option Bool => a.getD false) eq

def present (d : Data) (i : ℕ) := field d i 0
def colorNat (d : Data) (i : ℕ) := if field d i 1 then (if field d i 2 then 2 else 1) else 0

theorem facts (d : Data) (i : Fin (d.n*d.n)) :
    present d i.val=(d.table (edgeAt d i)).isSome ∧ marked d i.val=(d.table (edgeAt d i)).join.isSome ∧
      colorNat d i.val=(givenColor d.table (edgeAt d i)).val := by
  unfold present marked colorNat givenColor
  have zero := field_correct d i 0
  have one := field_correct d i 1
  have two := field_correct d i 2
  change field d i.val 0=((symbolBits (d.table (edgeAt d i)))[0]?).getD false at zero
  change field d i.val 1=((symbolBits (d.table (edgeAt d i)))[1]?).getD false at one
  change field d i.val 2=((symbolBits (d.table (edgeAt d i)))[2]?).getD false at two
  rw [zero,one,two]
  rcases d.table (edgeAt d i) with _|(_|c)
  · decide
  · decide
  · fin_cases c <;> decide

end PathExtension.BoardAccess

