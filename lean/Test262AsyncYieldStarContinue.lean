import Test262AsyncYieldStarSubmit

/-!
A non-final iterator result suspends the outer generator. A completed return bypasses the remainder of the body. Otherwise the script logs the delegated value and its explicit return performs an extra await. Nested requests are issued before settling their parent's callback result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def complete (d : Data) (req : Nat) (reply : Reply) : Transition := do
  let a ← d.running req
  let phase := if reply.done then Phase.completed else Phase.suspended
  return ({d with phase,active := some {a with received := some reply},replies := d.replies ++ [reply]},[.settle req (.fulfilled (result req))])

def completeInner (p : Program) (d : Data) (fresh req : Nat) (reply : Reply) :
    Transition := do
  let a ← d.running req
  if !reply.done || a.round.request.method == .leave then return ← complete d req reply
  let some (label,out) := p.body.tail | none
  let h := emit d.heap (.result label reply.value)
  return ({d with heap := h},awaited fresh (.text out) (.body req))

def delegateResult (p : Program) (d : Data) (fresh req : Nat) (adapter : Option Reply)
    (id : Nat) : Transition := do
  match adapter with
  | some reply =>
    guard (!d.binding.asyncMode && Async.Value.object id == wrapped req)
    completeInner p d fresh req reply
  | none =>
    guard d.binding.asyncMode
    let (reply,h) ← inspect p.setup d.heap id
    completeInner p {d with heap := h} fresh req reply

def observe (p : Program) (d : Data) (fresh req child : Nat) (value : Async.Value) :
    Transition := do
  let a ← d.active
  let reply ← a.received
  guard (req = a.req ∧ value = result req)
  let passed ← checkClaims p.setup d.heap reply a.round.tests
  let clear := {d with active := none}
  if !passed then
    return ({clear with claims := false},[.settle child (.rejected (.testError req))])
  let finish := Op.settle child Async.unitResult
  match a.later with
  | [] => return (clear,[finish])
  | turn :: rest =>
    let (next,ops) ← submit p clear fresh turn rest
    return (next,ops ++ [finish])

def finish (d : Data) (child : Nat) (paired : Bool) (reply : Async.Outcome) : Transition :=
  match reply with
  | .fulfilled v =>
    if paired then
      some ({d with signals := d.signals ++ [v]},[.settle child Async.unitResult])
    else some (d,[.settle child reply])
  | .rejected reason =>
    some ({d with signals := d.signals ++ [reason]},[.settle child Async.unitResult])

end JsProof.Test262.AsyncYieldStar
