import Test262ModuleAsyncState

/-!
Competing jobs share the module queue. A push callback returns its
new length. A comparison snapshots the log at invocation, which can
precede later pushes. Both arms of then($DONE,$DONE) run the same host
callback. No timers or foreign queues are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

-- The payloads are callback closures. The child promise is installed
-- before a reaction is subscribed, even for an already settled parent.
def attach (s : World) (id : Nat) (make : Nat → Reaction) : Option (Nat × World) := do
  let child := s.engine.fresh
  let t ← listen (alloc s) id (make child)
  return (child,t)

def push (s : World) (v : Datum) : World := {s with log := s.log ++ [v]}

def pushResult (s : World) (v : Datum) : V × World :=
  (.scalar (.number (.ofNat (s.log.length+1))),push s v)

def pushJob (s : World) (id : Nat) (v : Datum) : Outcome → Option World
  | .rejected r => settle s id (.rejected r)
  | .fulfilled _ =>
    let (length,t) := pushResult s v
    settle t id (.fulfilled length)

def compareJob (s : World) (id : Nat) (expected : List Datum) : Outcome → Option World
  | .rejected r => settle s id (.rejected r)
  | .fulfilled _ =>
    let snap := {s with compared := s.log :: s.compared}
    if s.log = expected then settle (checked snap true) id normal
    else
      let (e,t) := fresh (checked snap false) .error
      settle t id (.rejected e)

def notifyJob (s : World) (child : Nat) : Outcome → Option World
  | .fulfilled v | .rejected v => settle (report s v.truth) child normal

-- Each nested expression is Promise.resolve().then(callback). The
-- assignment installs the fresh *child*, not the already fulfilled
-- operand. When the current callback returns, it settles its own child.
def replacePromise (s : World) (x : String) (steps : List Update) : Option World := do
  guard (!steps.isEmpty)
  let (parent,t) ← started s normal
  let (child,u) ← attach t parent (fun id => .replace id x steps)
  bind u x (.promise child)

def replaceJob (s : World) (id : Nat) (name : String) (steps : List Update) :
    Outcome → Option World
  | .rejected r => settle s id (.rejected r)
  | .fulfilled _ => do
    let action :: tail := steps | none
    let t ← if tail.isEmpty then some s else replacePromise s name tail
    settle (push t (.number (.ofNat action.value))) id (.fulfilled (.scalar (.flag action.result)))

theorem push_length (s : World) (x : Datum) :
    (pushResult s x).1 = .scalar (.number (.ofNat (s.log.length+1))) ∧
    (pushResult s x).2.log = s.log ++ [x] := ⟨rfl,rfl⟩

theorem push_does_not_reorder (s : World) (v : Datum) :
    (push s v).engine.queue = s.engine.queue := rfl

theorem install_behind {s : World} {id : Nat} {r : Outcome}
    (present : s.engine.lookup id = some (.settled r)) (old : id < s.engine.fresh)
    (make : Nat → Reaction) :
    ∃ t, attach s id make = some (s.engine.fresh,t) ∧
      t.engine.queue = s.engine.queue ++ [(make s.engine.fresh,r)] ∧
      t.engine.lookup s.engine.fresh = some (.pending []) := by
  have previous : (alloc s).engine.lookup id = some (.settled r) :=
    (s.engine.alloc_preserves id old).trans present
  dsimp only [attach,listen]
  rw [Async.State.subscribe_settled previous]
  exact ⟨_,rfl,rfl,s.engine.allocated⟩

theorem compare_seen {s : World} {child expected t}
    (h : compareJob s child expected normal = some t) :
    t.compared = s.log :: s.compared ∧ t.assertions = s.assertions + 1 ∧
      (t.failures = s.failures ↔ s.log = expected) := by
  change compareJob s child expected (.fulfilled undef) = some t at h
  rw [compareJob] at h
  by_cases hit : s.log = expected
  · simp only [ite_eq_left hit] at h
    obtain ⟨_,_,step⟩ := Objects.Assign.bind_some_iff.mp h
    cases step
    exact ⟨rfl,rfl,⟨fun _ => hit,fun _ => rfl⟩⟩
  · simp only [ite_eq_right hit] at h
    obtain ⟨_,_,step⟩ := Objects.Assign.bind_some_iff.mp h
    cases step
    exact ⟨rfl,rfl,⟨fun e => False.elim (Nat.succ_ne_self _ e),fun eq => False.elim (hit eq)⟩⟩

end JsProof.Test262.ModuleAsync
