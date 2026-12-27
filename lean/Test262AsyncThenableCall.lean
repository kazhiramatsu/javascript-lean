import Test262AsyncThenableSyntax

/-!
The shared resolver cell is claimed synchronously, even for a pending
nested thenable. Each user attempt is logged, including those ignored.
The immediate executor receives a newly allocated capability. Registration
of its zero-parameter continuation captures the outer resolver pair.
A thrown then method invokes the same pair's reject function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open PromiseMethod (Pair World Tag)
open Async (Outcome bind_some)

def State.attempt (s : State) (cap : Pair) (r : Outcome) : Option State := do
  let w ← s.world.attempt cap r
  return s.replace w

def State.request (s : State) (cap : Pair) (r : Outcome) : Option State := do
  let next ← s.attempt cap r
  return next.log (.request cap r (s.world.claimed.contains cap.token))

def State.push (s : State) (n : Nat) : Option State := do
  let t ← s.world.append {} (.literal (.number (Values.Number.ofNat n)))
  return (s.replace t).log (.push n)

def action (cap : Pair) (s : State) : Action → Option State
  | .invoke r => s.request cap r
  | .increment => some (({s with count := s.count+1} : State).log .increment)
  | .push n => s.push n

def commands (cap : Pair) (s : State) : List Action → Option State
  | [] => some s
  | op::ops => do commands cap (← action cap s op) ops

theorem commands_append (cap : Pair) (s : State) (xs ys : List Action) :
    commands cap s (xs ++ ys) = (commands cap s xs >>= fun t => commands cap t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,commands]
    cases h : action cap s x with
    | none => rfl
    | some next => exact ih next

theorem State.claimed {s t : State} {cap : Pair} {r : Outcome}
    (called : s.request cap r = some t) : t.world.claimed.contains cap.token = true := by
  unfold request at called
  obtain ⟨u,valid,back⟩ := bind_some called
  unfold attempt at valid
  obtain ⟨w,hit,valid⟩ := bind_some valid
  cases valid
  cases back
  exact PromiseMethod.committed hit

theorem State.ignored {s : State} {cap : Pair} (old : s.world.claimed.contains cap.token = true)
    (next : Outcome) : s.request cap next = some (s.log (.request cap next true)) := by
  unfold request attempt
  rw [PromiseMethod.ignored old,old]
  rfl

theorem State.once {s t : State} {cap : Pair} {r : Outcome}
    (called : s.request cap r = some t) (later : Outcome) :
    t.request cap later = some (t.log (.request cap later true)) :=
  ignored (claimed called) later

theorem State.nested_pending {s : State} {cap : Pair} {v : Async.Value}
    (unused : s.world.claimed.contains cap.token = false)
    (object : PromiseMethod.nonScalar v = true) (different : v ≠ .promise cap.dest)
    (method : s.world.getThen v = .callable (.custom [])) :
    ∃ t, s.request cap (.fulfilled v) = some t ∧
      t.world.tasks.lookup cap.dest = s.world.tasks.lookup cap.dest ∧
      t.world.tasks.queue = s.world.tasks.queue ++
        [PromiseMethod.deferredJob cap.dest v (.custom [])] ∧
      ∀ reason, t.request cap (.rejected reason) =
        some (t.log (.request cap (.rejected reason) true)) := by
  obtain ⟨w,hit,same,queued,_⟩ := PromiseMethod.callable_then unused object different method
  let t := (s.replace w).log (.request cap (.fulfilled v) false)
  have result : s.request cap (.fulfilled v) = some t := by
    unfold request attempt
    rw [hit,unused]
    rfl
  exact ⟨t,result,same,queued,fun _ => once result _⟩

/-- An empty callback code marker carries no user syntax. The associated
continuation is resolved through the fresh result capability below. -/
def reaction (derived : Pair) : Tag :=
  .reaction derived (.thenPair (.callback []) (.callback []))

def State.listen (s : State) (source : Nat) (cb : Callback) : Option State := do
  let target := s.world.fresh
  let w ← s.world.allocate.listen source target.dest (reaction target)
  return {s with world := w,callbacks := (target,cb) :: s.callbacks}

def State.dispatch (s : State) (id : Nat) (receiver : Async.Value) : State :=
  let t := (s.world.log (.dispatch id receiver)).issue
  (s.replace t).log (.enter receiver (s.world.pair id))

def State.executor (s : State) := (s.replace s.world.allocate).log (.executor s.world.fresh)

def enter (s : State) (outer : Pair) : Body → Option State
  | .now code abrupt => do
    let t ← commands outer s code
    match abrupt with
    | none => return t
    | some reason => t.request outer (.rejected reason)
  | .later executor closure => do
    let inner := s.world.fresh
    let ready ← commands inner s.executor executor
    ready.listen inner.dest (.delayed outer closure)

def resume (s : State) (captured derived : Pair) (code : List Action) : Option State := do
  let t ← commands captured (s.log (.resume captured)) code
  t.attempt derived Async.unitResult

theorem fresh_inner (s : State) (id : Nat) (receiver : Async.Value) :
    let outer := s.world.pair id
    let inner := (s.dispatch id receiver).world.fresh
    inner.token = outer.token+1 ∧ inner.token ≠ outer.token :=
  ⟨rfl,Nat.ne_of_gt (Nat.lt_succ_self _)⟩

theorem deferred_capture {s t : State} {outer : Pair} {executor closure : List Action}
    (entered : enter s outer (.later executor closure) = some t) :
    ∃ ready, commands s.world.fresh s.executor executor = some ready ∧
      ready.listen s.world.fresh.dest (.delayed outer closure) = some t ∧
      t.callbacks = (ready.world.fresh,.delayed outer closure)::ready.callbacks := by
  rw [enter] at entered
  obtain ⟨ready,ran,done⟩ := bind_some entered
  refine ⟨ready,ran,done,?_⟩
  unfold State.listen at done
  obtain ⟨_,_,back⟩ := bind_some done
  cases back
  rfl

end JsProof.Test262.AsyncThenable
