import DecodeMachine
namespace PathExtension.ThreeCNF.Normalize
open CLRS.Chapter34 (CNFSym Literal decodeCNFVarIdx decodeLit decodeLits decodeCNF encLit encClause encCNF litSym litIndex)
open CLRS.Chapter34.Turing.PolyBuilder
open CLRS.Chapter34.CNFSym

inductive Mode | outside | base | sign (positive : Bool) | variableMark (positive : Bool) | index
  deriving DecidableEq, Fintype
open Mode

def polarity : Bool → CNFSym | true => posMark | false => negMark
def junk : List CNFSym := [posMark,varMark,endMark]

def baseAction : CNFSym → List CNFSym × Mode
  | clauseMark => ([clauseMark],base)
  | posMark => ([],sign true)
  | negMark => ([],sign false)
  | _ => (junk,base)

def prependOutput (out : List CNFSym) (r : List CNFSym × Mode) : List CNFSym × Mode := (out++r.1,r.2)

def spec : StatefulFlatMapSpec Mode CNFSym CNFSym where
  initial := outside
  action
    | outside,clauseMark => ([clauseMark],base)
    | outside,_ => ([],outside)
    | base,s => baseAction s
    | sign b,varMark => ([],variableMark b)
    | sign _,s => prependOutput junk (baseAction s)
    | variableMark b,endMark => ([polarity b,varMark,endMark],index)
    | variableMark _,s => prependOutput (junk++junk) (baseAction s)
    | index,endMark => ([endMark],index)
    | index,s => baseAction s
  finish
    | sign _ => junk
    | variableMark _ => junk++junk
    | _ => []

def run := rewriteStatefulFlatMapFrom spec

theorem index_other (s : CNFSym) (xs : List CNFSym) (h : s≠endMark) :
    run index (s::xs)=run base (s::xs) := by cases s <;> first | rfl | contradiction

theorem sign_other (b : Bool) (s : CNFSym) (xs : List CNFSym) (h : s≠varMark) :
    run (sign b) (s::xs)=junk++run base (s::xs) := by cases s <;> first | rfl | contradiction

theorem var_other (b : Bool) (s : CNFSym) (xs : List CNFSym) (h : s≠endMark) :
    run (variableMark b) (s::xs)=junk++junk++run base (s::xs) := by cases s <;> first | rfl | contradiction

theorem index_scan (xs : List CNFSym) (i : ℕ) :
    List.replicate i endMark ++ run index xs =
    List.replicate (decodeCNFVarIdx i xs).1 endMark ++ run base (decodeCNFVarIdx i xs).2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons s xs ih =>
    by_cases e : s=endMark
    · subst s
      change List.replicate i endMark ++ endMark::run index xs =
        List.replicate (decodeCNFVarIdx (i+1) xs).1 endMark ++ run base (decodeCNFVarIdx (i+1) xs).2
      rw [← ih (i+1),List.replicate_succ',List.append_assoc]; rfl
    · simp [decodeCNFVarIdx,e,index_other _ _ e]

theorem sign_scan (b : Bool) (xs : List CNFSym) :
    run (sign b) xs = encLit (decodeLit (polarity b::xs)).1 ++ run base (decodeLit (polarity b::xs)).2 := by
  rcases xs with _|⟨s,xs⟩
  · cases b <;> rfl
  · by_cases v : s=varMark
    · subst s
      rcases xs with _|⟨r,ys⟩
      · cases b <;> rfl
      · by_cases endR : r=endMark
        · subst r
          have eq := index_scan ys 0
          simp only [List.replicate_zero,List.nil_append] at eq
          cases b
          · change negMark::varMark::endMark::run index ys = negMark::varMark::(List.replicate ((decodeCNFVarIdx 0 ys).1+1) endMark ++ run base (decodeCNFVarIdx 0 ys).2)
            simp only [eq,List.replicate_succ,List.cons_append]
          · change posMark::varMark::endMark::run index ys = posMark::varMark::(List.replicate ((decodeCNFVarIdx 0 ys).1+1) endMark ++ run base (decodeCNFVarIdx 0 ys).2)
            simp only [eq,List.replicate_succ,List.cons_append]
        · change run (variableMark b) (r::ys) = _
          rw [var_other _ _ _ endR]
          cases b <;> cases r <;> first | rfl | contradiction
    · rw [sign_other b s xs v]
      cases b <;> cases s <;> first | rfl | contradiction

theorem literal_scan (s : CNFSym) (xs : List CNFSym) (h : s≠clauseMark) :
    run base (s::xs) = encLit (decodeLit (s::xs)).1 ++ run base (decodeLit (s::xs)).2 := by
  cases s with
  | clauseMark => contradiction
  | posMark => exact sign_scan true xs
  | negMark => exact sign_scan false xs
  | varMark | endMark => rfl

def tailEncoding (xs : List CNFSym) :=
  (decodeLits xs).1.flatMap encLit ++ encCNF (decodeCNF (decodeLits xs).2)

theorem base_exact (xs : List CNFSym) : run base xs=tailEncoding xs := by
  match xs with
  | [] => simp [run,tailEncoding,decodeLits.eq_1,decodeCNF.eq_1,encCNF,rewriteStatefulFlatMapFrom,spec]
  | s::rest =>
    by_cases h : s=clauseMark
    · subst s
      change clauseMark::run base rest = _
      rw [base_exact rest]
      simp [tailEncoding,decodeLits.eq_2,decodeCNF.eq_2,encCNF,encClause]
    · rw [literal_scan s rest h,base_exact (decodeLit (s::rest)).2]
      unfold tailEncoding
      rw [decodeLits.eq_3 s rest h]
      simp [List.append_assoc]
termination_by xs.length
decreasing_by all_goals first | exact CLRS.Chapter34.decodeLit_suffix_lt _ _ | simp

theorem normalize_exact (xs : List CNFSym) : run outside xs=encCNF (decodeCNF xs) := by
  induction xs with
  | nil => simp [run,decodeCNF.eq_1,encCNF,rewriteStatefulFlatMapFrom,spec]
  | cons s xs ih =>
    by_cases h : s=clauseMark
    · subst s
      change clauseMark::run base xs = _
      rw [base_exact]
      simp [decodeCNF.eq_2,tailEncoding,encCNF,encClause]
    · rw [decodeCNF.eq_3 s xs h]
      cases s <;> first | exact ih | contradiction

noncomputable def normalizerMachine : Turing.TM2ComputableInPolyTime id id (encCNF ∘ decodeCNF) := by
  have eq : rewriteStatefulFlatMap spec=encCNF ∘ decodeCNF := funext normalize_exact
  exact eq ▸ statefulFlatMap_computableInPolyTime spec
end PathExtension.ThreeCNF.Normalize
