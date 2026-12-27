import Test262AsyncTicksResolve

/-!
A pull first constructs its next result. Await then resolves that
result using the same constructor. A synchronous array has no return
method, so closing it on an abrupt constructor read preserves the error.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Values (Text)
open Async (Outcome)

inductive Wait where
  | unwrap
  | resume
  | reject
  deriving DecidableEq

structure Pull where
  wait : Wait
  events : List Observation
  ops : List Op
  fresh : Nat

def zero : Async.Value := .scalar (.number (Values.Number.ofNat 0))
def error : Outcome := .rejected (.object 0)
def result (id : Nat) : Async.Value := .object (id+1)
def ready (id : Nat) : Outcome := .fulfilled (result id)

-- Promise.resolve(0), one child per tick, the comparison, and $DONE.
def Program.outer (p : Program) : Nat := p.ticks.length + 3
def Program.payload (p : Program) : Nat := p.outer + 1

def awaited (hook : Hook) (next : Nat) (done : Bool) (v : Subject)
    (wait : Wait) (events : List Observation) (ops : List Op) : Option Pull := do
  let (seen,resolution) := resolve hook next v
  match resolution with
  | .fresh id value =>
    return ⟨wait,events ++ seen,ops ++
      [.alloc,.settle id (.fulfilled value),.on id (.resume id done)],id+1⟩
  | .reused id =>
    return ⟨wait,events ++ seen,ops ++ [.on id (.resume id done)],next⟩
  | .abrupt => none

def sync (hook : Hook) (payload id : Nat) (done : Bool) : Option Pull := do
  let subject := if done then Subject.ordinary Async.undef else .promise .payload payload
  let (seen,resolution) := resolve hook (id+1) subject
  match resolution with
  | .reused wrapper =>
    awaited hook (id+1) done (.promise .result id) .unwrap seen
      [.alloc,.on wrapper (.unwrap id done)]
  | .fresh wrapper v =>
    awaited hook (id+2) done (.promise .result id) .unwrap seen
      [.alloc,.alloc,.settle wrapper (.fulfilled v),.on wrapper (.unwrap id done)]
  | .abrupt =>
    guard (!done)
    awaited hook (id+1) done (.promise .result id) .reject (seen ++ [.close])
      [.alloc,.settle id error]

def pull (mode : Iterator) (hook : Hook) (payload id : Nat) (done : Bool) : Option Pull :=
  match mode with
  | .direct => awaited hook id done (.ordinary (result id)) .resume [] []
  | .wrapped => awaited hook (id+1) done (.promise .result id) .resume []
      [.alloc,.settle id (ready id)]
  | .sync => sync hook payload id done

theorem direct (hook : Hook) (payload id : Nat) (done : Bool) :
    pull .direct hook payload id done = some
      ⟨.resume,[],[.alloc,.settle id (ready id),.on id (.resume id done)],id+1⟩ := rfl

theorem wrapped (hook : Hook) (payload id : Nat) (done : Bool) :
    pull .wrapped hook payload id done = some
      ⟨.resume,[.lookup .result (hook.getter .result)],
        [.alloc,.settle id (ready id),.on id (.resume id done)],id+1⟩ := by
  cases hook <;> rfl

theorem first (label : Text) (payload id : Nat) :
    pull .sync (.inherited label) payload id false = some
      ⟨.unwrap,[.lookup .payload (.inherited label),.lookup .result (.inherited label)],
        [.alloc,.on payload (.unwrap id false),.on id (.resume id false)],id+1⟩ := rfl

theorem abrupt (label : Text) (payload id : Nat) :
    pull .sync (.ownThrow label) payload id false = some
      ⟨.reject,[.lookup .payload .throws,.close,.lookup .result .intrinsic],
        [.alloc,.settle id error,.on id (.resume id false)],id+1⟩ := rfl

theorem exhausted (hook : Hook) (payload id : Nat) :
    pull .sync hook payload id true = some
      ⟨.unwrap,[.lookup .result (hook.getter .result)],
        [.alloc,.alloc,.settle (id+1) Async.unitResult,.on (id+1) (.unwrap id true),
          .on id (.resume id true)],id+2⟩ := by
  cases hook <;> rfl

def lookups (mode : Iterator) (hook : Hook) (done : Bool) : List Observation :=
  match mode with
  | .direct => []
  | .wrapped => [.lookup .result (hook.getter .result)]
  | .sync =>
    if done then [.lookup .result (hook.getter .result)]
    else match hook with
      | .inherited label => [.lookup .payload (.inherited label),.lookup .result (.inherited label)]
      | .ownThrow _ => [.lookup .payload .throws,.close,.lookup .result .intrinsic]

def initialWait : Iterator → Hook → Bool → Wait
  | .sync,.ownThrow _,false => .reject
  | .sync,_,_ => .unwrap
  | _,_,_ => .resume

theorem pull_shape {mode hook payload id done packet}
    (h : pull mode hook payload id done = some packet) :
    packet.events = lookups mode hook done ∧ packet.wait = initialWait mode hook done := by
  cases mode <;> cases hook <;> cases done <;> cases h <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncTicks
