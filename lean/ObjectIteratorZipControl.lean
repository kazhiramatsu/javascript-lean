import ObjectIteratorZipFinish
import ObjectIteratorControlLaws

/-!
Brand-checked helper requests after acquisition. The continuation keeps
each lane separately and exposes its phase through the existing helper
cell. A return before the first yield marks completed before CloseAll.
A return resuming a yield executes cleanup under the executing phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

open Helper (Request Memory Cell phase completed finishClose output)

structure Machine (S : Type) where
  ops : Hooks (Cell S)
  prototype : ObjectId
  mode : Mode
  format : Format

structure Response (S : Type) where
  answer : Helper.Answer S
  lanes : List Lane := []

def closeResult (proto : ObjectId) (out : Helper.Closing S) : Response S :=
  {answer := finishClose proto out}

def finish (m : Machine S) : Result (Cell S) → Option (Response S)
  | (.typeError,t) => some {answer := (.typeError,phase t .completed)}
  | (.throwValue e,t) => some {answer := (.throwValue e,phase t .completed)}
  | (.normal none,t) => some {answer := completed m.prototype (phase t .completed)}
  | (.normal (some row),t) => do
    let obj ← make m.format row.values
    let (id,t') := t.allocate obj
    return ⟨output m.prototype (.object id) false (phase t' (.suspendedYield none)),row.lanes⟩

def next (m : Machine S) (xs : List Lane) (h : Memory S) : Option (Response S) := do
  let result ← scan m.ops m.mode xs {} (phase h .executing)
  finish m result

def leave (m : Machine S) (xs : List Lane) (h : Memory S) : Option (Response S) :=
  (closeAll m.ops (live xs) h (.normal ())).map (closeResult m.prototype)

def resume (m : Machine S) (xs : List Lane) (h : Memory S) (request : Request) :
    Option (Response S) :=
  match h.extra.phase,request with
  | .executing,_ => some ⟨(.typeError,h),xs⟩
  | .completed,_ => some {answer := completed m.prototype h}
  | .suspendedStart,.leave => leave m xs (phase h .completed)
  | .suspendedYield none,.leave => leave m xs (phase h .executing)
  | .suspendedStart,.next | .suspendedYield none,.next => next m xs h
  | .suspendedYield (some _),_ => none

inductive Resumed (m : Machine S) (xs : List Lane) (h : Memory S) :
    Request → Response S → Prop where
  | busy (active : h.extra.phase = .executing) :
      Resumed m xs h q ⟨(.typeError,h),xs⟩
  | complete (past : h.extra.phase = .completed) :
      Resumed m xs h q {answer := completed m.prototype h}
  | before (start : h.extra.phase = .suspendedStart)
      (closed : Unwound m.ops (phase h .completed) (.normal ()) (live xs) closedResult) :
      Resumed m xs h .leave (closeResult m.prototype closedResult)
  | after (saved : h.extra.phase = .suspendedYield none)
      (closed : Unwound m.ops (phase h .executing) (.normal ()) (live xs) closedResult) :
      Resumed m xs h .leave (closeResult m.prototype closedResult)
  | advance (ready : h.extra.phase = .suspendedStart ∨ h.extra.phase = .suspendedYield none)
      (moved : Scanned m.ops m.mode xs {} (phase h .executing) segment)
      (emit : finish m segment = some out) : Resumed m xs h .next out

variable {m : Machine S} {xs : List Lane} {h : Memory S} {q : Request} {out : Response S}

theorem resume_iff : resume m xs h q = some out ↔ Resumed m xs h q out := by
  constructor
  · intro ok
    unfold resume at ok
    cases state : h.extra.phase <;> rw [state] at ok
    · cases q with
      | leave =>
        obtain ⟨_,run,rfl⟩ := Assign.map_some ok
        exact .before state (closeAll_iff.mp run)
      | next =>
        obtain ⟨_,run,emit⟩ := Assign.bind_some_iff.mp ok
        exact .advance (.inl state) (scan_iff.mp run) emit
    · cases ok; exact .busy state
    · next inner =>
      cases inner with
      | some _ => cases ok
      | none =>
        cases q with
        | leave =>
          obtain ⟨_,run,rfl⟩ := Assign.map_some ok
          exact .after state (closeAll_iff.mp run)
        | next =>
          obtain ⟨_,run,emit⟩ := Assign.bind_some_iff.mp ok
          exact .advance (.inr state) (scan_iff.mp run) emit
    · cases ok; exact .complete state
  · intro ok
    unfold resume
    cases ok with
    | busy state | complete state => rw [state]
    | before state c | after state c =>
      rw [state]; dsimp only [leave]; rw [c.run]; rfl
    | advance ready steps emit =>
      cases ready with
      | inl state | inr state =>
        rw [state]; dsimp only [next]; rw [steps.run]; exact emit

theorem Resumed.unique {other} (x : Resumed m xs h q out) (y : Resumed m xs h q other) :
    out = other := Option.some.inj ((resume_iff.mpr x).symm.trans (resume_iff.mpr y))

theorem reentered {answer} (blocked : Helper.immediate m.prototype h q = some answer) :
    ∃ reply, Resumed m xs h q reply ∧ reply.answer = answer := by
  unfold Helper.immediate at blocked
  cases state : h.extra.phase <;> rw [state] at blocked <;> cases blocked
  · exact ⟨_,.busy state,rfl⟩
  · exact ⟨_,.complete state,rfl⟩

end JsProof.Objects.Iteration.Zip
