import FlowTypedWithCopy
import FlowTypedReplacementPlan
import Test262TypedWith

/-! The index hook is reached before the replacement hook. A thrown
value is allocated in the same heap as the receiver and later calls.
Record the heap at the return of each method invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithComposition
open TypedWith
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open ByteConversions (Column)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.Linear (Code effect ask ask_iff)
open Flow (Runs)
variable {a : Snapshot} {w : Witness} {i k n : Nat} {le : Bool} {v x y : Datum} {ys : Column}
  {s t : Objects.DataViews.History}
open GeneratorMeta (V num str)
open Flow.TypedRanges (Decision replacement replacement_iff)
open TypedRangeComposition (port callable models)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
variable {m : TypedWith.Mode} {c : TypedWith.Call} {h u : TypedWith.Memory}
  {out : Objects.Completion Decision} {area : TypedWith.Area} {p : TypedWith.Program}

def dispatch (m : TypedWith.Mode) : Dispatcher (List TypedWith.Event) Empty Empty :=
  fun fn self args =>
    match m with
    | .plain => .done .typeError
    | .order => .read fun h => .write (record h fn self args) (.done (.normal (num 0)))
    | .abrupt => .read fun h =>
      let (id,t) := raised h fn self args
      .write t (.done (.throwValue (.object id)))

theorem dispatches (m : TypedWith.Mode) :
    Dispatches Flow.Linear.machine (dispatch m) (invoke m) := by
  intro fn self args heap result post
  rw [Flow.Linear.runs_iff]
  cases m <;> rfl

def planFor (a : Snapshot) (m : TypedWith.Mode) (c : TypedWith.Call) :=
  replacement (port (fun _ => a.record.length) (dispatch m) callable false) c.offset c.value

theorem plan_iff :
    Trace (planFor a m c) h out u ↔ Objects.TypedArrays.Replacement.Checked
      (machine m a.record.length) h c.offset c.value (out,u) :=
  replacement_iff (models (dispatches m) (fun _ => a.record.length) callable false)

abbrev Receipt := Objects.Completion Decision × TypedWith.Memory

def issue (a : Snapshot) (m : TypedWith.Mode) (c : TypedWith.Call) : Code TypedWith.Memory Receipt :=
  (planFor a m c).bind fun result => .read fun post => .done (result,post)

theorem issue_iff {post : TypedWith.Memory} :
    Trace (issue a m c) h (out,post) u ↔ Objects.TypedArrays.Replacement.Checked
      (machine m a.record.length) h c.offset c.value (out,u) ∧ post = u := by
  rw [← plan_iff,issue,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,finish⟩
    cases finish
    rename_i last
    cases last
    exact ⟨ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨_,_,ran,.read .done⟩

end JsProof.Test262.TypedWithComposition
