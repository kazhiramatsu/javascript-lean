import Test262ResourceEffectStart

/-! Await two distinct promises returned by the same stack, or monitor an asynchronous assertion through the checked helper and its adoption jobs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

namespace Jobs
open ResourceQueue (State promise settle subscribe thenDo)

/-- A ticket assignment writes the returned object, not its internal
promise id. A later read checks the object → promise association. -/
def bindStart (env : Env) (m : Machine) (x : String) : Option (Ticket × Machine) := do
  let (ticket,t) ← begin env m "stack"
  let u ← assign ⟨env,t.queue.world⟩ x (.object ticket.handle)
  return (ticket,{t with queue := {t.queue with world := u.heap}})

def ticketAt (f : Frame) (x : String) (ticket : Ticket) : Bool :=
  decide (lookup f.env f.heap x = some (.object ticket.handle) ∧
    f.heap.extra.store.promise ticket.handle = some ticket.out)

def prepare (f : Frame) : Option (Nat × Machine) := do
  let (a,t) ← bindStart f.env (seed f.heap) "p1"
  let (b,u) ← bindStart f.env t "p2"
  let h := u.queue.world
  guard (a.out ≠ b.out ∧ a.handle ≠ b.handle)
  guard (load .async h 2 "Promise" = some (.object 18))
  guard (load .async h 18 "all" = some (.object 42))
  guard (ticketAt ⟨f.env,h⟩ "p1" a && ticketAt ⟨f.env,h⟩ "p2" b)
  let (_,h) ← makeArray h [.object a.handle,.object b.handle]
  let (out,s) := promise {u.queue with world := h}
  let (_,s) ← thenDo s a.out (.pair out 0)
  let (_,s) ← thenDo s b.out (.pair out 1)
  return (out,{u with queue := s})

def together (f : Frame) : Option World := do
  let (out,m) ← prepare f
  let s ← observe f.env m out
  let some (.fulfilled (.object _)) := s.finished | none
  guard (s.indices = [0,1] ∨ s.indices = [1,0])
  return s.world

theorem both_observed {f h} (ok : together f = some h) :
    ∃ out m q s i, prepare f = some (out,m) ∧ subscribe m.queue out .observe = some q ∧
      Trace f.env {m with queue := q} s ∧ s.finished = some (.fulfilled (.object i)) ∧
      (s.indices = [0,1] ∨ s.indices = [1,0]) ∧ s.world = h := by
  obtain ⟨⟨out,m⟩,started,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,watched,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨q,listen,run⟩ := Assign.bind_some_iff.mp watched
  cases done : s.finished with
  | none => rw [done] at tail; cases tail
  | some r =>
    rw [done] at tail
    cases r with
    | rejected => cases tail
    | fulfilled v =>
      cases v <;> try cases tail; done
      obtain ⟨_,order,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact ⟨out,m,q,s,_,started,listen,drained run,done,gate.mp order,rfl⟩

/-- The helper creates an outer promise and invokes the callback
synchronously. Its rejection is forwarded through the bridge. -/
def listen (s : State) (ctor outer output : Nat) : Option State := do
  let (bridge,t) := promise s
  let (_,t) ← thenDo t output (.forward bridge)
  let (checked,t) ← thenDo t bridge (.checkType ctor)
  let t := ResourceReject.enqueue t (.adopt checked outer)
  subscribe t outer .observe

theorem type_error (s : State) (outer output : Nat) :
    listen s 20 outer output = ResourceReject.listen s outer output := rfl

def tryCall (f : Frame) (ctor : ObjectId) : Option Machine := do
  let (outer,q) := promise {world := f.heap}
  let (caller,q) := promise q
  let (ticket,m) ← begin f.env {queue := q} "stack"
  let t ← subscribe m.queue ticket.out (.relay caller)
  let s ← listen t ctor outer caller
  return {m with queue := s}

def rejection (f : Frame) : Option World := do
  let ctor ← f.env.errorClass
  let m ← tryCall f ctor
  let s ← drain f.env 64 m
  guard (s.finished = some ResourcePromise.success)
  return s.world

theorem rejection_observed {f h} (ok : rejection f = some h) :
    ∃ ctor m s, f.env.errorClass = some ctor ∧ tryCall f ctor = some m ∧
      Trace f.env m s ∧ s.finished = some ResourcePromise.success ∧ s.world = h := by
  obtain ⟨ctor,known,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨m,start,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨s,run,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,accepted,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨ctor,m,s,known,start,drained run,gate.mp accepted,rfl⟩

end Jobs

end JsProof.Test262.ResourceEffect
