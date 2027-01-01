import FlowDataViewBuffer
import FlowLinearOptional
import Test262DataViewScope

/-!
Select or allocate the backing buffer before installing the view.
The capacity is taken from the overlay containing detachments and
checks the offset before the extent. Both a Uint8Array alias and a
DataView retain exactly the chosen buffer identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Objects.DataViews Flow.Linear
open Flow
open TypedArrayBrands (Store Buffer Allocation V)
open DataViewRange (State Arg Init Hook)
variable {h k : State}
variable {S A B C E : Type} {s t u : S}


def heap : Projection Store State :=
  projection State.heap (fun h store => {h with heap := store})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def install (typed : Bool) (obj : ObjectId) (offset count : Nat) : Code State V :=
  heap.lift id (allocate (if typed then .typed ⟨.uint8,obj,offset,some count⟩
                          else .dataView obj offset count))

def attach (typed : Bool) (offset : Nat) (length : Option Nat) : V → Code State V
  | .object obj => .read fun s =>
    match s.observe obj with
    | .detached => .blocked "dead backing buffer"
    | .live size =>
      let count := length.getD (size-offset)
      Linear.require (offset ≤ size)
        (Linear.require (offset + count ≤ size) (install typed obj offset count))
  | _ => .blocked "invalid backing buffer"

def view (typed : Bool) (source : Buffer) (offset : Nat) (length : Option Nat) : Code State V :=
  (heap.lift id (buffer source)).bind (attach typed offset length)

def initializer (typed : Bool) (source : Buffer) (offset : Nat) (length : Option Nat) : Init :=
  if typed then .bytes source offset length else .view source offset length

def materialize (h : State) (typed : Bool) (obj : ObjectId) (offset : Nat)
    (length : Option Nat) : Option (V × State) := do
  let .live size := h.observe obj | none
  guard (offset ≤ size)
  let count := length.getD (size-offset)
  guard (offset+count ≤ size)
  let a := if typed then Allocation.typed ⟨.uint8,obj,offset,some count⟩
           else Allocation.dataView obj offset count
  return (.object h.heap.next,{h with heap := h.heap.push a})

theorem attach_eq (h : State) (typed : Bool) (obj offset : Nat) (length : Option Nat) :
    effect (attach typed offset length (.object obj)) h = materialize h typed obj offset length := by
  rw [attach,effect,materialize]
  cases h.observe obj with
  | detached => rfl
  | live size =>
    dsimp only
    rw [require_eq]
    apply continue_eq
    intro
    rw [require_eq]
    apply continue_eq
    intro
    rfl

theorem view_eq (h : State) (typed : Bool) (source : Buffer) (offset : Nat) (length : Option Nat) :
    effect (view typed source offset length) h = (initializer typed source offset length).eval h := by
  have ready : (initializer typed source offset length).eval h = (do
      let (.object obj,store) ← source.eval h.heap | none
      materialize {h with heap := store} typed obj offset length) := by
    cases typed <;> rfl
  rw [ready,view,sequence,lift_eq,buffer_eq]
  change ((source.eval h.heap).map _ >>= _) = _
  cases source.eval h.heap with
  | none => rfl
  | some pair =>
    obtain ⟨v,store⟩ := pair
    cases v with
    | object obj => exact attach_eq {h with heap := store} typed obj offset length
    | primitive | symbol => rfl

end JsProof.Test262.DataViewFlow
