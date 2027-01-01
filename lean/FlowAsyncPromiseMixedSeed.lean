import FlowAsyncPromiseOrderDispatch
import Test262AsyncPromiseMixedSetup

/-!
The seed starts a native promise or an inner Promise.all. Assign a
listener only for an explicit reaction. Same-constructor wrapping is
proved to preserve both the promise reference and the full store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (collect collect_eq leaf leaf_eq listen listen_eq)

def start : Seed → Code Async.Value
  | .immediate b x => leaf (.head (.immediate b (.literal x.value)))
  | .executor x => leaf (.head (.construct [.invoke true (.literal x.value)]))
  | .nested x => (leaf (.head (.immediate true (.literal x.value)))).bind fun p =>
    collect .all [p]

theorem start_eq (seed : Seed) (s : State) : effect (start seed) s = source s seed := by
  cases seed with
  | immediate => rw [start,source,leaf_eq]
  | executor => rw [start,source,leaf_eq]
  | nested x =>
    rw [start,Flow.Linear.sequence,leaf_eq,source]
    cases AsyncPromiseOrder.leaf s (.head (.immediate true (.literal x.value))) with
    | none => rfl
    | some p => obtain ⟨v,t⟩ := p; exact collect_eq .all [v] t

def paired {A : Type} (p : A × Rules × State) := ((p.1,p.2.1),p.2.2)

def subscribe (rules : Rules) (id : Nat) (seed : Seed) : Option Reaction → Code (Nat × Rules)
  | none => .done (id,rules)
  | some link => .read fun s =>
    let cap := s.world.fresh
    (listen id (.client ⟨.absent,.absent⟩)).bind fun _ =>
      .done (cap.dest,(cap,⟨seed,link⟩)::rules)

theorem subscribe_eq (rules : Rules) (id : Nat) (seed : Seed) (link : Option Reaction)
    (s : State) :
    effect (subscribe rules id seed link) s = (register s rules id seed link).map paired := by
  cases link with
  | none => rfl
  | some x =>
    rw [subscribe,effect,Flow.Linear.resume,listen_eq,register]
    cases s.listen id (.client ⟨.absent,.absent⟩) <;> rfl

def wrapAgain (id : Nat) (again : Bool) : Code Async.Value :=
  if again then (lift (PromiseMethodComposition.immediate false (.promise id))).bind
    fun same => .done (.promise same)
  else .done (.promise id)

theorem wrap_eq (id : Nat) (again : Bool) (s : State) :
    effect (wrapAgain id again) s = wrap s id again := by
  cases again with
  | false => rfl
  | true =>
    rw [wrapAgain,ite_eq_left rfl,Flow.Linear.sequence,lift_eq,PromiseNative.immediate_eq]
    rfl

theorem retained (id : Nat) (again : Bool) (s : State) :
    Flow.VM.Trace expansion (Flow.VM.start (wrapAgain id again) s)
      (Flow.VM.start (.done (.promise id)) s) :=
  Flow.Linear.trace_iff.mpr ((wrap_eq ..).trans (wrapped ..))

end JsProof.Test262.AsyncPromiseMixedComposition
