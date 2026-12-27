import Test262AsyncRejectFlow

/-!
In the array case Promise.reject executes during script initialization.
The outer request uses ID 1. On other paths the outer request is allocated
first. The same rejection object is propagated to that exact request.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Command Machine)

def Source.first : Source → Nat
  | .expression | .via .array _ => 0
  | .direct => 1
  | .via .nested _ => 2

def Source.outer : Source → Nat
  | .via .array _ => 1
  | _ => 0

def Source.base : Source → Nat
  | .expression => 1
  | .direct => 2
  | .via .. => 3

def Source.links : Source → List Link
  | .expression => []
  | .direct => [⟨.yieldValue,1,0⟩]
  | .via .nested u => [⟨.inner,2,1⟩,⟨.outer u,1,0⟩]
  | .via .array u => [⟨.bridge,0,2⟩,⟨.outer u,2,1⟩]

theorem Source.connected (src : Source) : Chain src.first src.links src.outer := by
  cases src with
  | expression => exact .endAt
  | direct => exact .more (k := ⟨.yieldValue,1,0⟩) .endAt
  | via p u =>
    cases p with
    | nested => exact .more (k := ⟨.inner,2,1⟩) (.more (k := ⟨.outer u,1,0⟩) .endAt)
    | array => exact .more (k := ⟨.bridge,0,2⟩) (.more (k := ⟨.outer u,2,1⟩) .endAt)

def Source.sync (e : Async.Value) : Source → List Event
  | .expression => [.allocateReason false,.enter,.expressionThrew e,.assigned 0 e]
  | .direct => [.allocateReason true,.enter,.assigned 1 e]
  | .via .nested u => [.allocateReason true,.enter,.next .nested u.arguments,.assigned 2 e]
  | .via .array u => [.allocateReason true,.assigned 0 e,.enter,.next .array u.arguments,.firstElement]

def Source.trace (src : Source) (e : Async.Value) := src.sync e ++ events src.links e

def Source.prepare (e : Async.Value) : Source → List Command
  | .expression => [.alloc,.settle 0 (.rejected e)]
  | .direct => [.alloc,.alloc,.settle 1 (.rejected e)]
  | .via .nested _ => [.alloc,.alloc,.alloc,.settle 2 (.rejected e)]
  | .via .array _ => [.alloc,.settle 0 (.rejected e),.alloc,.alloc]

def Source.register (src : Source) : List Command :=
  src.links.map (fun k => .on k.input .resume) ++
    [.alloc,.on src.outer .first,.alloc,.on src.base .recover]

def launch (src : Source) (e : Async.Value) : Option Machine := do
  let t ← AsyncEdge.issue {} (src.prepare e ++ src.register)
  return ⟨none,t⟩

def Event.request : Event → Option (Producer × List Async.Value)
  | .next p args => some (p,args)
  | _ => none

def Event.notified : Event → Option (Nat × Async.Value)
  | .assigned slot reason => some (slot,reason)
  | _ => none

def Event.close : Event → Bool
  | .readReturn => true
  | _ => false

def Event.escaped : Event → Bool
  | .shift _ | .readValue | .secondElement => true
  | _ => false

theorem requests (p : Producer) (u : Use) (e : Async.Value) :
    ((Source.via p u).trace e).filterMap Event.request = [(p,u.arguments)] := by
  cases p <;> rfl

theorem Source.order (src : Source) (e : Async.Value) :
    (src.trace e).filterMap Event.notified =
      (src.first,e) :: src.links.map (fun k => (k.output,e)) := by
  cases src with
  | via p => cases p <;> rfl
  | _ => rfl

theorem Source.closed (src : Source) (e : Async.Value) :
    (src.trace e).filter Event.close = (match src with | .via .array _ => [.readReturn] | _ => []) := by
  cases src with
  | via p => cases p <;> rfl
  | _ => rfl

theorem Source.stopped (src : Source) (e : Async.Value) :
    (src.trace e).any Event.escaped = false := by
  cases src with
  | via p => cases p <;> rfl
  | _ => rfl

end JsProof.Test262.AsyncReject
