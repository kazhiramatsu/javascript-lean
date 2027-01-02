import FlowTypedCallbackWriteElement
import FlowTypedSetStoreHistory
import FlowSeries
import Test262IteratorFloat

/-! Primitive numeric conversion cannot change the caller heap or
the capacity. Thus every successful standard write, even a missed
index, yields a suitable starting state for the next instruction. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open TypedSetStoreComposition (assertResult assert_iff)
open TypedWriteComposition (put put_iff)
open IteratorFloat (Assignment Standard)

def write (e : Element) (le : Bool) (x : Entry) :=
  assertResult (put IteratorFloat.inert (layout e le) (.ofNat x.index) (item x.value)) (.normal true)

theorem write_iff :
    Trace (write e le x) (room n e h) () (room n e t) ↔ Assignment n e le h x.index x.value t :=
  assert_iff.trans put_iff

theorem stays {s : TypedArrayWrite.State Unit}
    (ok : Runs machine (write e le x) (room n e h) () s) : s = room n e s.bytes := by
  have ran := put_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr ok))
  cases ran with
  | done cast update =>
    cases cast with
    | scalar first _ =>
      cases first
      cases update <;> rfl

theorem standard_iff :
    Trace (Flow.Series.compile (write e le) xs) (room n e h) () (room n e t) ↔
      Standard n e le h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · intro eq
      cases (congrArg TypedArrayWrite.State.bytes eq : h = t)
      exact .done
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨s,first,rest⟩
      have shape := stays first
      rw [shape] at first rest
      exact .write (write_iff.mp (Flow.VM.execution_iff.mpr first)) (ih.mp rest)
    · intro ok
      cases ok with
      | write one tail =>
        exact ⟨_,Flow.VM.execution_iff.mp (write_iff.mpr one),ih.mpr tail⟩

end JsProof.Test262.ResizeFloat
