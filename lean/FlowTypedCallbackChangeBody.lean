import FlowTypedCallbackChangeTape
import FlowTypedCallbackCalled
import Test262TypedCallbackChangeMutable

/-! One callback records a read and then every planned effect, in order.
The next slot uses this entire journal. The invocation count advances
only when a callback, rather than a reduction seed, was evaluated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)

open Objects.ArrayCallback (Trail Event)
open TypedArrayStates (callbackId)
variable {q : Task} {out : Trail Journal} {call : Objects.ArrayCallback.Invocation}

def appendStep (x : TypedCallbackChange.Step) : Code Memory Unit := .read fun h =>
  .write {h with extra := {h.extra with steps := h.extra.steps ++ [x]}} (.done ())

theorem append_eq (xs : List TypedCallbackChange.Step) (h : Memory) :
    store (Flow.Series.compile appendStep xs) h =
      some {h with extra := {h.extra with steps := h.extra.steps ++ xs}} := by
  induction xs generalizing h with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then]
    change store (Flow.Series.compile appendStep xs)
      {h with extra := {h.extra with steps := h.extra.steps ++ [x]}} = _
    rw [ih]; dsimp only
    rw [List.append_assoc]; rfl

def body : Flow.Callback.Entry.Body Journal Task := fun q call =>
  Flow.Linear.insist (decide (call.callback = .object callbackId ∧ call.thisArg = .undef)) <|
    Flow.Linear.fetch (arguments q.method call.args) fun (x,i) =>
      .read fun h =>
        Flow.Linear.fetch (q.body h.extra.calls i x) fun (actions,r) =>
          (Flow.Series.compile appendStep (.read i x::actions)).bind fun _ =>
            .read fun t =>
              .write {t with extra := {t.extra with calls := t.extra.calls+1}}
                (.done (.normal (.primitive r)))

theorem body_eq (q : Task) (call : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (body q call) h = q.invoke h call := by
  rw [body,Task.invoke,Flow.Linear.test]
  apply continue_eq; intro
  apply lookup_eq; rintro ⟨x,i⟩
  rw [effect]
  apply lookup_eq; rintro ⟨actions,r⟩
  rw [Flow.Linear.resume,append_eq]
  rfl

theorem supported (q : Task) : Flow.Callback.Typed.Supports body q q.get q.machine :=
  ⟨fun _ _ _ => rfl,body_eq q⟩

def Loop (q : Task) (out : Trail Journal) : Prop :=
  Flow.Callback.Typed.Trace body q q.get q.machine initial out

theorem loop_iff : Loop q out ↔ Objects.TypedArrays.Callback.Traversal
    q.machine initial q.machine.loop.begin 0 out :=
  Flow.Callback.Typed.trace_iff (supported q)

theorem Loop.issued {e : Event} (loop : Loop q out) (seen : e ∈ out.events)
    (named : e.call = some call) :
    ∃ prior answer t, Flow.VM.Trace expansion (Flow.VM.start (body q call) prior)
      (Flow.VM.start (.done answer) t) ∧ ∀ mode, Bound q mode call prior (answer,t) := by
  obtain ⟨prior,answer,t,hit,ran⟩ :=
    Flow.Callback.Typed.Trace.called loop (supported q) seen named
  exact ⟨prior,answer,t,ran,bound hit⟩

end JsProof.Test262.TypedCallbackChangeComposition
