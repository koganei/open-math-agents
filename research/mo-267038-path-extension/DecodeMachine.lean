import NativeDecode
import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.StatefulFlatMap
namespace PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym)
open CLRS.Chapter34.Turing.PolyBuilder

abbrev Phase := Unit ⊕ (Bool ⊕ Bool × Bool)

def groupMachine : StatefulFlatMapSpec Phase Bool (Option CNFSym) where
  initial := .inl ()
  action
    | .inl (),a => ([],.inr (.inl a))
    | .inr (.inl a),b => ([],.inr (.inr (a,b)))
    | .inr (.inr (a,b)),c => ([unpack3 a b c],.inl ())
  finish
    | .inl () => []
    | _ => [none]

def packets : List Bool → List (Option CNFSym)
  | [] => []
  | a::b::c::rest => unpack3 a b c :: packets rest
  | _ => [none]

theorem packet_run (xs : List Bool) : rewriteStatefulFlatMap groupMachine xs=packets xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | [a,b] => rfl
  | a::b::c::rest =>
    change unpack3 a b c :: rewriteStatefulFlatMap groupMachine rest = unpack3 a b c :: packets rest
    rw [packet_run rest]
termination_by xs.length

theorem packet_decode (xs : List Bool) : (packets xs).mapM id=readBits xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | [a,b] => rfl
  | a::b::c::rest =>
    simp only [packets,List.mapM_cons,id_eq,readBits,packet_decode rest]
termination_by xs.length

/-- The machine spells out invalid and truncated triples with a distinguished output symbol. -/
noncomputable def packetMachine : Turing.TM2ComputableInPolyTime id id packets := by
  have eq : rewriteStatefulFlatMap groupMachine=packets := funext packet_run
  exact eq ▸ statefulFlatMap_computableInPolyTime groupMachine

theorem packet_symbolic (xs : List CNFSym) : packets (BlockCode.word columns xs)=xs.map some := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : packets (BlockCode.word columns (x::xs)) = some x :: packets (BlockCode.word columns xs) := by cases x <;> rfl
    rw [eq,ih]; rfl

theorem packets_length (xs : List Bool) : (packets xs).length=(xs.length+2)/3 := by
  match xs with
  | [] => rfl
  | [a] => norm_num [packets]
  | [a,b] => norm_num [packets]
  | a::b::c::tail => simp only [packets,List.length_cons,packets_length tail]; omega
termination_by xs.length
end PathExtension.ThreeCNF
