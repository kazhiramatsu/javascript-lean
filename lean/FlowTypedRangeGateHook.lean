import FlowTypedRangeSeries
import Test262TypedRangeGate

/-! Record the receiver and arguments before allocating the error.
The two test hooks throw newly allocated objects with distinct
prototypes even when their runs start at the same next free address. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGateComposition
open TypedRangeGate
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
open TypedRangeComposition (step step_iff callable select Found found_iff Across across_iff)
open TypedSetGate (layout)
open TypedSetTables (view)
variable {p : TypedRangeGate.Program} {e : Element} {f : Factory} {n : Option Nat}
  {h t : Memory} {out : Objects.Completion Command}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedTransferPlans (raw raw_effect)

def fire : Dispatcher (List Event) Empty Empty := fun fn self args => .read fun h =>
  .write {h with extra:=(fn,self,args)::h.extra} <| .read fun saved =>
    let obj : Objects.Object := {prototype:=some (if fn = 1 then 5 else 6)}
    let (id,heap) := saved.allocate obj
    .write heap (.done (.throwValue (.object id)))

theorem dispatches : Dispatches Flow.Linear.machine fire call := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff]
  rfl

theorem later_throw :
    Trace (raw fire callable (.object later)) start (.throwValue (.object 7))
      (raised start 2 (.object later) []).2 ∧
    (raised start 2 (.object later) []).2 ≠ (expected true).2 := by
  rw [Trace,Flow.Linear.trace_iff,raw_effect dispatches]
  exact distinct_throw

def issue (p : TypedRangeGate.Program) (size : Option Nat) :=
  step (fun _ => size) fire callable (isBig p.family) p.request

theorem issue_iff : Trace (issue p n) h out t ↔
    Objects.TypedArrays.Ranges.Runs (execute p n) h p.request (out,t) :=
  step_iff dispatches _ callable _

theorem stops (ran : Trace (issue p n) start (expected p.expectTest).1 (expected p.expectTest).2)
    (plan : Command) (t : Memory) : ¬ Trace (issue p n) start (.normal plan) t := by
  intro other
  have eq := Option.some.inj ((Flow.Linear.trace_iff.mp ran).symm.trans
    (Flow.Linear.trace_iff.mp other))
  cases known : p.expectTest <;> rw [known] at eq <;> cases eq

end JsProof.Test262.TypedRangeGateComposition
