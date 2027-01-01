import FlowAsyncPromiseOrderDispatch
import FlowLinearIsolate
import Test262AsyncPromiseInputsAcquire

/-!
Allocate the capability, consult resolve and the iterator method, and
call next only when acquisition reaches it. The observer sees the
original thrown value or a newly allocated error as appropriate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseIter (Event)
abbrev ProbeCode := Flow.Linear.Code AsyncPromiseIter.Trace

def note (e : Event) (k : ProbeCode Fault) : ProbeCode Fault :=
  .read fun es => .write (es ++ [e]) k

def inspectIterator (bad : Bad) : ProbeCode Fault :=
  note .resolveGet <| note .symbolGet <|
    match bad with
    | .number _ | .errorObject | .getterObject _ => .done .typeError
    | .getterThrows => .done .ordinaryError
    | .nextThrows => note .enter <| note .nextGet <| note .advance (.done .saved)

theorem iterator_eq (bad : Bad) :
    effect (inspectIterator bad) [] = missing bad := by
  cases bad <;> rfl

theorem iterator_stops (bad : Bad) :
    ∃ kind es, Flow.VM.Trace expansion (Flow.VM.start (inspectIterator bad) [])
      (Flow.VM.start (.done kind) es) ∧
      .valueGet ∉ es ∧ .returnGet ∉ es ∧ .close ∉ es := by
  obtain ⟨kind,es,h,closed⟩ := missing_total bad
  exact ⟨kind,es,Flow.Linear.trace_iff.mpr ((iterator_eq bad).trans h),closed⟩

def errorValue : Fault → Small Async.Value
  | .saved => PromiseMethodComposition.evaluate {} (.read "error")
  | .typeError | .ordinaryError => PromiseMethodComposition.evaluate {} .errorObject

theorem error_eq (k : Fault) (w : World) :
    effect (errorValue k) w = k.obtain w := by
  cases k <;> exact PromiseNative.returned (PromiseMethodComposition.evaluate_exact ..)

def abrupt (bad : Bad) : Small Origin :=
  PromiseNative.grant.bind fun cap =>
    (Flow.Linear.isolate [] (inspectIterator bad)).bind fun p =>
      (errorValue p.1).bind fun v =>
        (PromiseNative.attempt cap (.rejected v)).bind fun _ =>
          .done (.abrupt cap ⟨p.1,v,p.2⟩)

theorem reject_eq (bad : Bad) (s : State) :
    effect (lift (abrupt bad)) s = AsyncPromiseInputs.reject s bad := by
  rw [lift_eq,abrupt,Flow.Linear.sequence,PromiseNative.grant_eq,AsyncPromiseInputs.reject]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,iterator_eq]
  cases missing bad with
  | none => rfl
  | some p =>
    obtain ⟨kind,es⟩ := p
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,error_eq]
    cases kind.obtain s.world.allocate with
    | none => rfl
    | some q =>
      obtain ⟨v,w⟩ := q
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,PromiseNative.attempt_eq]
      cases w.attempt s.world.fresh (.rejected v) <;> rfl

end JsProof.Test262.AsyncPromiseInputsComposition
