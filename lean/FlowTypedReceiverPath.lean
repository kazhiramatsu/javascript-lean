import FlowTypedReceiverPut
import Test262TypedArrayWritePath

/-! Follow an ordinary prototype prefix, stopping if an own property
intercepts the request. On success enter the numeric dispatcher.
Fuel includes the typed receiver. -/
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
variable {A : Type}

def through (c : Layout) (k : Key) (body : Code (TypedArrayWrite.State S) A) :
    Nat → Nat → Code (TypedArrayWrite.State S) A
  | 0,_ => .blocked "prototype depth"
  | fuel+1,id =>
    if id = c.id then body
    else .read fun s => fetch (s.heap.node id) fun obj =>
      match obj.own k,obj.prototype with
      | none,some parent => through c k body fuel parent
      | _,_ => .blocked "missing or shadowed destination"

theorem through_effect (c : Layout) (k : Key) (body : Code (TypedArrayWrite.State S) A)
    (fuel base : Nat) (s : TypedArrayWrite.State S) :
    effect (through c k body fuel base) s =
      if TypedArrayWrite.path c s k fuel base then effect body s else none := by
  induction fuel generalizing base with
  | zero => rfl
  | succ fuel ih =>
    rw [through,TypedArrayWrite.path]
    by_cases same : base = c.id
    · rw [ite_eq_left same,ite_eq_left same]; rfl
    · rw [ite_eq_right same,ite_eq_right same,effect]
      cases s.heap.node base with
      | none => rfl
      | some obj =>
        dsimp only [fetch]
        have either {A : Type} (a : Option A) : a = none ∨ ∃ x, a = some x := by
          cases a with
          | none => exact .inl rfl
          | some v => exact .inr ⟨v,rfl⟩
        rcases either (obj.own k) with absent|⟨_,absent⟩ <;>
          rcases either obj.prototype with parent|⟨p,parent⟩ <;>
          simp only [absent,parent] <;> try rfl
        exact ih p

def indexed (hook : Primitive S) (call : Calls S) (c : Layout)
    (k : Key) (x recv : Objects.Value) :=
  fetch (TypedArrayIndex.route k) fun
    | .numeric n => setAt hook call c k n x recv
    | .ordinary => .blocked "ordinary key"

theorem indexed_effect (hook : Primitive S) (call : Calls S) (c : Layout) (k : Key)
    (x recv : Objects.Value) (s : TypedArrayWrite.State S) :
    effect (indexed hook call c k x recv) s = TypedArrayWrite.setIndexed hook call c s k x recv := by
  rw [indexed,TypedArrayWrite.setIndexed]
  cases TypedArrayIndex.route k with
  | none => rfl
  | some route =>
    cases route with
    | ordinary => rfl
    | numeric => exact setAt_effect ..

theorem send_iff :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (through c k (indexed hook call c k x recv) fuel base) s)
      (Flow.VM.start (.done result) t) ↔
      TypedArrayWrite.Sent hook call c s fuel base k x recv (result,t) := by
  rw [Flow.Linear.trace_iff,through_effect,indexed_effect,← TypedArrayWrite.send_iff,TypedArrayWrite.send]

end JsProof.Test262.TypedReceiver
