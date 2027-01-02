import Test262TypedAnswerAny
import FlowTypedAnswerFile
import FlowTypedDenseVisits

/-! The outer Array.forEach supplies a value and caption by ordinary
property reads. Check the same row identities, execution log and
the paired seeded and unseeded typed reductions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedAnswerAnyComposition
open TypedAnswerAny
open TypedDenseVisits (Loop loop_iff logOf rows rows_iff)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
open Objects.ArrayCallback.Dense.Table (refs)
open Objects.Assign (indexKey)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {p : TypedAnswerAny.Program} {x : Item} {i : Nat}

def read (p : TypedAnswerAny.Program) (i : Nat) (x : Item) : Code Unit Unit :=
  (expect (p.heap.node (5+i) = some (encode x))).bind fun _ =>
  (expect (Objects.Arrays.slot ((refs 5 p.table).map some) i = some (.object (5+i)))).bind fun _ =>
  (executeAt (TypedIntrinsic.read noCall (5+i) (indexKey 0) 1)
    p.heap (.normal x.value) p.heap).bind fun _ =>
    executeAt (TypedIntrinsic.read noCall (5+i) (indexKey 1) 1)
      p.heap (.normal (.primitive (.text x.caption))) p.heap

theorem read_iff : Trace (read p i x) () () () ↔ Visible p i x := by
  rw [read,followed,expect_iff,followed,expect_iff,followed,executeAt_iff,executeAt_iff]
  exact ⟨fun ⟨obj,row,f,s⟩ =>
    ⟨obj,row,TypedIntrinsic.trace_iff.mp f,TypedIntrinsic.trace_iff.mp s⟩,
    fun old => ⟨old.object,old.outer,TypedIntrinsic.trace_iff.mpr old.first,
      TypedIntrinsic.trace_iff.mpr old.second⟩⟩

def Checked (p : TypedAnswerAny.Program) :=
  p.fold.folds = true ∧ 5 + p.table.length ≤ TypedAnswer.base ∧
  Loop encode p.table {} {} noCall (accepts (p.sample.cells p.family) p.fold) ∧
  Trace (rows (logOf p.table) (read p) 0 p.table) () () () ∧
  TypedAnswerComposition.Checked p.core

theorem checked_iff : Checked p ↔ TypedAnswerAny.Passed p := by
  rw [Checked,loop_iff,rows_iff,TypedAnswerComposition.checked_iff]
  exact ⟨fun ⟨fold,n,loop,look,core⟩ =>
    ⟨fold,n,loop,fun i x hit => read_iff.mp (look i x hit),core⟩,
    fun old => ⟨old.folds,old.reserved,old.outer,fun i x hit =>
      read_iff.mpr (old.items i x hit),old.typed⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedAnswerAny.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedAnswerAny.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedAnswerAnyComposition
