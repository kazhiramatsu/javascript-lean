import FlowLinearQuery
import FlowDataViewEvents
import Test262TypedImmutableIndex

/-! Integer indexed own property descriptors use the indexed byte
value and one mutability bit for both writable and configurable.
Ordinary keys consult the actual object instead. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableProbe
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {d : Option Descriptor} {i : Nat}

def descriptor (lock : Protection) (a : Snapshot) (n : Number) : Code Unit (Option Descriptor) :=
  match locate a.record n with
  | .hit i => .read fun _ =>
    let raw := (a.span i).read a.bytes
    let x := (TypedArrayResize.format a.record.view.element).decode raw
    let enabled := !lock a.record.view.buffer
    .done (some (.data x enabled true enabled))
  | _ => .done none

theorem descriptor_eq (lock : Protection) (a : Snapshot) (n : Number) :
    eval (descriptor lock a n) = some (TypedImmutableIndex.descriptor lock a n) := by
  rw [descriptor,TypedImmutableIndex.descriptor]
  cases locate a.record n <;> rfl

def own (lock : Protection) (a : Snapshot) (h : Heap S) (k : Key) : Code Unit (Option Descriptor) :=
  fetch (route k) fun
    | .numeric n => descriptor lock a n
    | .ordinary => fetch (h.node a.record.id) fun obj => .done (obj.own k)

theorem own_eq (lock : Protection) (a : Snapshot) (h : Heap S) (k : Key) :
    eval (own lock a h k) = TypedImmutableIndex.own lock a h k := by
  rw [own,Flow.Linear.Query.lookup,TypedImmutableIndex.own]
  cases route k with
  | none => rfl
  | some tag =>
    cases tag with
    | numeric => exact descriptor_eq ..
    | ordinary =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.Query.lookup]
      cases h.node a.record.id <;> rfl

theorem own_iff : Trace (own lock a h k) () d () ↔
    TypedImmutableIndex.own lock a h k = some d := by
  rw [Trace,Flow.Linear.Query.trace,own_eq]

theorem frozen (key : TypedArrayIndex.Classified k (.numeric n))
    (hit : TypedArrayIndex.Valid a.record n i) (locked : lock a.record.view.buffer = true) :
    Trace (own lock a h k) () d () ↔ d = some (.data (a.value i) false true false) := by
  rw [own_iff,TypedImmutableIndex.own_numeric _ _ _ key,TypedImmutableIndex.present locked hit,
    Option.some.injEq]
  exact eq_comm

end JsProof.Test262.ImmutableProbe
