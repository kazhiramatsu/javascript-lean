import FlowTypedRangeFile
import Test262TypedRangeReturn

/-! Postfix increment inside valueOf updates the captured binding
but supplies the earlier primitive to the caller. The conversion is
outside the element loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturnComposition
open TypedRangeReturn
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff sequence_iff
  present present_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedRangeDetach (layout active)
open ByteConversions (Column)
open Objects.DataViews (Bytes History zeros Encoding)
variable {p : TypedRangeReturn.Program} {e : Element} {f : Factory} {n : Nat}
  {w : Witness} {le : Bool} {log prior : History} {mem : Bytes} {r : Row} {k : Family}
  {q : Request} {plan : Command} {x : Datum} {v : V}
open Compound.BinaryArithmetic (sum)
open Flow.OrdinaryAccess (Dispatcher Dispatches)

def fire : Dispatcher State Empty Empty := fun fn self args =>
  if fn = incrementer ∧ self = .object holder ∧ args = [] then
    .read fun h =>
      let old := h.extra.variableValue
      match Objects.Update.adjust sum .inc old with
      | some next =>
        .write {h with extra:=⟨next,h.extra.calls+1⟩} (.done (.normal (incrementOp.returned old next)))
      | none => .done .typeError
  else .done .typeError

theorem dispatches : Dispatches Flow.Linear.machine fire call := by
  intro fn self args h r t
  rw [Flow.Linear.runs_iff]
  unfold fire call
  dsimp only
  split
  · rw [effect]
    cases Objects.Update.adjust sum .inc h.extra.variableValue <;> rfl
  · rfl

theorem postfix_return {h : Memory} (ok : Objects.Update.adjust sum .inc h.extra.variableValue = some v) :
    Trace (fire incrementer (.object holder) []) h (.normal h.extra.variableValue)
      {h with extra:=⟨v,h.extra.calls+1⟩} := by
  rw [Trace,Flow.Linear.trace_iff,fire,ite_eq_left ⟨rfl,rfl,rfl⟩,effect]
  dsimp only
  rw [ok]; rfl

def callable (v : V) := decide (v = .object incrementer)

def issue (k : Family) (size : Option Nat) (q : Request) :=
  step (fun _ => size) fire callable (isBig k) q

theorem issue_iff {h t : Memory} {size : Option Nat} {out : Objects.Completion Command} :
    Trace (issue k size q) h out t ↔
    Objects.TypedArrays.Ranges.Runs (machine k size) h q (out,t) :=
  step_iff dispatches _ callable _

end JsProof.Test262.TypedRangeReturnComposition
