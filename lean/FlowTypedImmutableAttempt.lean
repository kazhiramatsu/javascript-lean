import FlowTypedImmutableResponse
import FlowLinearGuard

/-! Read the heap on entry and retain the descriptor-conversion
heap before invoking [[DefineOwnProperty]]. Abrupt conversion skips
the definition. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Flow.Linear (isolate isolate_iff require require_iff)
open Flow (Runs)

def attempt (lock : Protection) (hook : Primitive S) (c : Layout) (hooks : Hooks S)
    (i : Nat) : Code (State S) (Objects.Completion Bool) :=
  .read fun s =>
    (isolate s.heap (Flow.DescriptorEffect.descriptor hooks
      (TypedIntrinsic.dispatch hooks.call) 1 (.object i))).bind fun converted =>
      .write {s with heap := converted.2} <|
        match converted.1 with
        | .normal f => define lock hook c (indexKey 0) f
        | .typeError => .done .typeError
        | .throwValue x => .done (.throwValue x)

theorem attempt_run {o : Objects.Object} (hooks : Hooks S) (hook : Primitive S)
    (here : h.node i = some o) (read : Gather o fields) (change : Apply lock a fields answer) :
    Runs machine (attempt lock hook (fromView a) hooks i)
      (fromHeap a h) (.normal answer) (fromHeap a h) :=
  .read <| Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp (read S hooks h i here),rfl⟩,
      .write (Flow.VM.execution_iff.mp (change S h hook))⟩

def reflectStep (lock : Protection) (hook : Primitive S) (c : Layout)
    (hooks : Hooks S) (i : Nat) (answer : Bool) : Code (State S) Unit :=
  (attempt lock hook c hooks i).bind fun value => require (value = .normal answer) (.done ())

def directStep (lock : Protection) (hook : Primitive S) (c : Layout)
    (hooks : Hooks S) (i : Nat) (bad : Bool) : Code (State S) Unit :=
  (attempt lock hook c hooks i).bind fun value =>
    require (TypedArrayWrite.orThrow c.id value =
      if bad then .typeError else .normal (.object c.id)) (.done ())

theorem reflected {o : Objects.Object} (hooks : Hooks S) (hook : Primitive S)
    (here : h.node i = some o) (read : Gather o fields) (change : Apply lock a fields answer) :
    Runs machine (reflectStep lock hook (fromView a) hooks i answer) (fromHeap a h) () (fromHeap a h) :=
  Runs.bind_iff.mpr ⟨_,_,attempt_run hooks hook here read change,require_iff.mpr ⟨rfl,.done⟩⟩

theorem direct {o : Objects.Object} (hooks : Hooks S) (hook : Primitive S)
    (here : h.node i = some o) (read : Gather o fields) (change : Apply lock a fields answer)
    (ok : TypedArrayWrite.orThrow a.record.id (.normal answer) =
      if bad then .typeError else .normal (.object a.record.id)) :
    Runs machine (directStep lock hook (fromView a) hooks i bad) (fromHeap a h) () (fromHeap a h) :=
  Runs.bind_iff.mpr ⟨_,_,attempt_run hooks hook here read change,require_iff.mpr ⟨ok,.done⟩⟩

end JsProof.Test262.ImmutableDefineFlow
