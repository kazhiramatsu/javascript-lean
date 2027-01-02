import JModelIteratorConsumerBoundary
import JModelIteratorFinalUpdate

/-!
The finalizer commits its field change before returning a freshly allocated object. A subsequent request on an already returned machine preserves the older nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
open IteratorRelease (returns leave)
open Keyed.Constructor (doneKey valueKey)
variable {args : List V}

def descriptor (f : Finalizer) (args : List V) : Objects.Object :=
  let extra := match f with
    | .flag _ false => []
    | _ => [(valueKey,Descriptor.fresh (args.headD .undef))]
  {prototype := some root, properties := (doneKey,.fresh (on true)) :: extra}

def finish (i : ObjectId) (f : Finalizer) (args : List V) : Code Memory ObjectId :=
  (change i f).bind fun _ => FromClient.allocate (descriptor f args)

theorem finished :
    Ends (finish i f args) h j t ↔
      ∃ w, Ends (change i f) h () w ∧ w.allocate (descriptor f args) = (j,t) := by
  rw [finish,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,w,modify,made⟩
    exact ⟨w,modify,IteratorConsumerVM.allocate_iff.mp made⟩
  · rintro ⟨w,modify,made⟩
    exact ⟨(),w,modify,IteratorConsumerVM.allocate_iff.mpr made⟩

theorem leave_iff :
    Ends (finish i f args) h j t ↔ leave h i f args = (.normal (.object j),t) := by
  rw [finished]
  constructor
  · rintro ⟨w,modify,made⟩
    rw [leave,change_iff.mp modify]
    change IteratorTrace.allocate w (descriptor f args) = _
    rw [IteratorTrace.allocate,made]
  · intro ok
    rw [leave] at ok
    cases e : IteratorRelease.update h i f with
    | none => rw [e] at ok; cases ok
    | some w =>
      rw [e] at ok
      change IteratorTrace.allocate w (descriptor f args) = _ at ok
      cases ok
      exact ⟨w,change_iff.mpr e,rfl⟩

theorem invoked :
    Ends (finish i spec.finalizer args) h j t ↔
      (IteratorRelease.hooks spec i a).call IteratorClosure.userReturn (.object i) args h =
        (.normal (.object j),t) := by
  change _ ↔ (if (IteratorClosure.userReturn == IteratorClosure.userReturn &&
    (Objects.Value.object i == Objects.Value.object i)) then leave h i spec.finalizer args
    else IteratorInputs.hooks.call IteratorClosure.userReturn (.object i) args h) = _
  rw [show (Objects.Value.object i == Objects.Value.object i) = true from beq_self_eq_true _]
  exact leave_iff

theorem repeated {frame : IteratorTrace.Frame} {w : Memory} {x y : Objects.Completion V}
    (inactive : h.extra.phase ≠ .executing)
    (first : Ends (IteratorFrames.resume ops i frame .leave) h x w)
    (second : Ends (IteratorFrames.resume ops i frame q) w y t) :
    ∃ id, y = .normal (.object id) ∧ IteratorResult.Created w
      (IteratorTrace.machine ops i frame).prototype .undef true id t :=
  IteratorRelease.repeat_preserves inactive
    (IteratorFrames.resume_iff.mp first) (IteratorFrames.resume_iff.mp second)

theorem repeated_exact {frame : IteratorTrace.Frame} {w : Memory} {x y : Objects.Completion V}
    (inactive : h.extra.phase ≠ .executing)
    (first : Ends (IteratorFrames.resume ops i frame .leave) h x w)
    (second : Ends (IteratorFrames.resume ops i frame q) w y t) :
    y = .normal (.object w.nodes.length) ∧ t =
      (IteratorResult.create w (IteratorTrace.machine ops i frame).prototype .undef true).2 := by
  have closed : w.extra.phase = .completed :=
    Iteration.Helper.returned_completed (IteratorFrames.resume_iff.mp first) inactive
  exact AsyncMachine.unique second (IteratorSuspend.done (m:=IteratorTrace.machine ops i frame)
    (body:=IteratorFrames.work ops i frame) closed)

end JsProof.JSCert.Registered.IteratorFinalizers
