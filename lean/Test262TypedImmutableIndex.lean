import ObjectTypedImmutable
import Test262TypedArrayWritePath

/-!
TC39 Immutable ArrayBuffers proposal §§10.4.5.1 and 10.4.5.5.
https://tc39.es/proposal-immutable-arraybuffer/#sec-typedarray-set
A numeric lookup reads a lane and reports the mutability of the
buffer in both attributes. A numeric write checks protection before
comparing Receiver, trying to convert the value or validating the
integer index. The ordinary paths delegate through a missing prefix.
Non-numeric writes belong to the separate ordinary dispatcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedImmutableIndex
open Objects
open TypedArrays.Immutable (Protection)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (Layout State Primitive Reaches)
open Values (Number)

def descriptor (locked : Protection) (a : Snapshot) (n : Number) : Option Descriptor :=
  match TypedArrayIndex.locate a.record n with
  | .hit i =>
    let mutable := !locked a.record.view.buffer
    some (.data (a.value i) mutable true mutable)
  | _ => none

variable {S : Type} {locked : Protection} {a : Snapshot} {n : Number} {i : Nat}

theorem descriptor_unlocked (ok : locked a.record.view.buffer = false) (n : Number) :
    descriptor locked a n = a.descriptor n := by
  unfold descriptor TypedArrayIndex.Snapshot.descriptor
  cases TypedArrayIndex.locate a.record n <;> try rfl
  rw [ok]
  rfl

theorem present (yes : locked a.record.view.buffer = true) (hit : Valid a.record n i) :
    descriptor locked a n = some (.data (a.value i) false true false) := by
  rw [descriptor,hit.run,yes]; rfl

theorem present_iff :
    (descriptor locked a n).isSome = true ↔ ∃ j, Valid a.record n j := by
  unfold descriptor
  constructor
  · intro has
    cases whereAt : TypedArrayIndex.locate a.record n <;> rw [whereAt] at has <;> try cases has
    exact ⟨_,TypedArrayIndex.valid_iff.mp whereAt⟩
  · rintro ⟨j,hit⟩
    rw [hit.run]
    rfl

def own (locked : Protection) (a : Snapshot) (h : Heap S) (k : Key) :
    Option (Option Descriptor) := do
  match ← TypedArrayIndex.route k with
  | .ordinary => return (← h.node a.record.id).own k
  | .numeric n => return descriptor locked a n

theorem own_numeric (locked : Protection) (a : Snapshot) (h : Heap S)
    (tag : Classified k (.numeric n)) : own locked a h k = some (descriptor locked a n) := by
  rw [own,tag.run]; rfl

theorem own_unlocked (ok : locked a.record.view.buffer = false) (h : Heap S) (k : Key) :
    own locked a h k = TypedArrayIndex.inspect a h k := by
  rw [own,TypedArrayIndex.inspect]
  cases TypedArrayIndex.route k with
  | none => rfl
  | some kind =>
    cases kind with
    | ordinary => rfl
    | numeric n => exact congrArg some (descriptor_unlocked ok n)

def send (locked : Protection) (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (fuel id : Nat) (k : Key) (v receiver : Objects.Value) : Option (TypedArrayWrite.Outcome S Bool) :=
  if TypedArrayWrite.path c s k fuel id then do
    let .numeric n ← TypedArrayIndex.route k | none
    if locked c.view.buffer then return (.normal false,s)
    TypedArrayWrite.setAt hook call c s k n v receiver
  else none

variable {c : Layout} {s : State S} {k : Key} {fuel id : Nat}

theorem send_unlocked (ok : locked c.view.buffer = false) (hook : Primitive S)
    (call : Calls S) (v receiver : Objects.Value) :
    send locked hook call c s fuel id k v receiver =
      TypedArrayWrite.send hook call c s fuel id k v receiver := by
  rw [send,TypedArrayWrite.send,TypedArrayWrite.setIndexed,ok]
  rfl

theorem blocked (path : Reaches c s k fuel id) (tag : Classified k (.numeric n))
    (yes : locked c.view.buffer = true) (hook : Primitive S) (call : Calls S) (v receiver : Objects.Value) :
    send locked hook call c s fuel id k v receiver = some (.normal false,s) := by
  rw [send,path.run,tag.run,yes]
  rfl

end JsProof.Test262.TypedImmutableIndex
