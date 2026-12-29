import Test262AsyncPromise

/-!
In this fragment there is one source of reactions at a time. Allocate
a promise for each import, the result of catch, and the async callback
observed by the harness. No rejection is observed by the host as
unhandled. The throw value is not copied by await or the handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleFailure

inductive Reaction where
  | save
  | resume
  | forward
  | rejected
  | complete
  deriving Repr

abbrev State := Async.State Reaction

namespace Jobs

def beginTest : Option State :=
  ({} : State).alloc.subscribe 0 .complete

def completed : Async.Outcome := .fulfilled (.scalar .undef)

def finish (s : State) : Bool := Id.run do
  let some final := s.settle 0 completed | return false
  let [(.complete,.fulfilled (.scalar .undef))] := final.queue | return false
  return final.unhandled.isEmpty

/-- Settle the dynamic import after registering its handler. Save the
    rejection object in the outer binding, fulfil the promise produced
    by catch with undefined, then consume the await continuation. -/
def caught (id : Nat) : Option (Nat × State) := do
  let s ← beginTest
  let first := s.fresh
  let a ← s.alloc.subscribe first .save
  let next := a.fresh
  let b ← a.alloc.subscribe next .resume
  let c ← b.settle first (.rejected (.object id))
  let [(.save,.rejected (.object saved))] := c.queue | none
  let d ← ({c with queue := []} : State).settle next completed
  let [(.resume,.fulfilled (.scalar .undef))] := d.queue | none
  guard d.unhandled.isEmpty
  return (saved,{d with queue := []})

/-- The wrapper only exports the deferred namespace. Its own namespace
    has no export named then, so a normal fulfilment can resume the
    destructuring declaration. -/
def forward (s : State) (id : Nat) : Option (Nat × State) := do
  let a ← s.alloc.subscribe s.fresh .forward
  let b ← a.settle s.fresh (.fulfilled (.object id))
  let [(.forward,.fulfilled (.object value))] := b.queue | none
  guard b.unhandled.isEmpty
  return (value,{b with queue := []})

def missing (id : Nat) : Option (Nat × State) := do
  let s ← beginTest
  let a ← s.alloc.subscribe s.fresh .rejected
  let b ← a.settle s.fresh (.rejected (.object id))
  let [(.rejected,.rejected (.object saved))] := b.queue | none
  guard b.unhandled.isEmpty
  return (saved,{b with queue := []})

theorem caught_identity (id : Nat) :
    (caught id).map (fun r => (r.1,finish r.2)) = some (id,true) := rfl

theorem forward_identity (id next : Nat) :
    (do
      let (err,s) ← caught id
      let (ns,t) ← forward s next
      return (err,ns,finish t)) = some (id,next,true) := rfl

theorem missing_identity (id : Nat) :
    (missing id).map (fun r => (r.1,finish r.2)) = some (id,true) := rfl

end Jobs
end JsProof.Test262.ModuleFailure
