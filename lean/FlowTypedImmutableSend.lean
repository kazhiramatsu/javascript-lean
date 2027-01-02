import FlowTypedReceiverPath
import Test262TypedImmutableIndex

/-! Immutable-buffer extension of the same numeric dispatcher. The
protection check precedes the receiver branch. In particular a missing
integer index cannot bypass denial by using another receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReceiver
open Flow.Linear (Code effect fetch)
open Objects (Key Calls Heap)
open TypedArrayWrite (Layout Primitive)
open Values (Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {call : Calls S}
  {s t : TypedArrayWrite.State S} {x recv : Objects.Value} {k : Key} {n : Number}
  {result : Objects.Completion Bool} {fuel base : Nat}
open Objects.TypedArrays.Immutable (Protection)
variable {locked : Protection}

def protectedSet (locked : Protection) (hook : Primitive S) (call : Calls S) (c : Layout)
    (fuel base : Nat) (k : Key) (x recv : Objects.Value) :=
  through c k (fetch (TypedArrayIndex.route k) fun
    | .numeric index => .read fun _ =>
      if locked c.view.buffer then .done (.normal false) else setAt hook call c k index x recv
    | .ordinary => .blocked "ordinary key") fuel base

theorem protected_effect (locked : Protection) (hook : Primitive S) (call : Calls S)
    (c : Layout) (s : TypedArrayWrite.State S) (fuel base : Nat) (k : Key) (x recv : Objects.Value) :
    effect (protectedSet locked hook call c fuel base k x recv) s =
      TypedImmutableIndex.send locked hook call c s fuel base k x recv := by
  rw [protectedSet,through_effect,TypedImmutableIndex.send]
  cases TypedArrayWrite.path c s k fuel base with
  | false => rfl
  | true =>
    cases TypedArrayIndex.route k with
    | none => rfl
    | some tag =>
      cases tag with
      | ordinary => rfl
      | numeric index =>
        cases locked c.view.buffer with
        | true => rfl
        | false => exact setAt_effect ..

theorem protected_iff :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (protectedSet locked hook call c fuel base k x recv) s)
      (Flow.VM.start (.done result) t) ↔
    TypedImmutableIndex.send locked hook call c s fuel base k x recv = some (result,t) := by
  rw [Flow.Linear.trace_iff,protected_effect]

theorem denied_before_position (path : TypedArrayWrite.Reaches c s k fuel base)
    (tag : TypedArrayIndex.Classified k (.numeric n)) (lock : locked c.view.buffer = true) :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (protectedSet locked hook call c fuel base k x recv) s)
      (Flow.VM.start (.done result) t) ↔ result = .normal false ∧ t = s := by
  rw [protected_iff,TypedImmutableIndex.blocked path tag lock,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

end JsProof.Test262.TypedReceiver
