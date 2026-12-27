import Test262AsyncPromise

/-!
ECMA-262 (2025), §§14.10, 27.2.1, 27.2.2, 27.6.3. The entry, its
first .then result and the terminal .then result have capability indices
0, 1 and 2. Later indices are allocated in order. The async generator's
return awaits its operand before completing the sole request. Its boxed
iterator result is a fresh non-thenable object carrying {value,done:true}.

A successful callback returns Promise.resolve(assertions()), where
assertions has no explicit return. Resolving capability 1 with that native
promise queues a thenable job, not an immediate settlement. This local
extension is restricted to that fresh, distinct promise and pristine then.
The returned promise of the implicit then call is tracked too.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values

inductive Job where
  | awaitReturn | inspect | thenable | forward | report
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Ledger := Async.State Job

structure Queue (A : Type) where
  ledger : Ledger
  heap : A
  whenReady : A
  iterator : Option Datum := none
  reported : Bool := false

variable {A : Type}

def launch (generator : Bool) (x : Datum) (h ready : A) : Option (Queue A) := do
  let s := ({} : Ledger).alloc.alloc.alloc
  let s ← if generator then do
      let ready ← s.alloc.settle s.fresh (.fulfilled (.scalar x))
      ready.subscribe s.fresh .awaitReturn
    else s.settle 0 (.fulfilled (.scalar x))
  let s ← s.subscribe 0 .inspect
  let s ← s.subscribe 1 .report
  return {ledger := s,heap := h,whenReady := ready}

def operand (iterator : Option Datum) : Async.Outcome → Option Datum
  | .fulfilled (.object 0) => iterator
  | .fulfilled (.scalar v) => if iterator.isNone then some v else none
  | _ => none

def undef : Async.Outcome := .fulfilled (.scalar .undef)

-- Only 'thenable' carries this job's promise reference as an argument.
-- It is never stored in a fulfilled promise.
def defer (s : Ledger) (id : Nat) : Ledger :=
  { s with queue := s.queue ++ [(.thenable,.fulfilled (.promise id))] }

def beginAdoption (s : Queue A) (h : A) : Option (Queue A) := do
  let ready ← s.ledger.alloc.settle s.ledger.fresh undef
  return { s with ledger := defer ready s.ledger.fresh, heap := h }

def consume (act : Datum → A → Option A) (s : Queue A) (task : Job)
    (r : Async.Outcome) : Option (Queue A) := do
  let p := s.ledger
  match task with
  | .awaitReturn =>
    let .fulfilled (.scalar x) := r | none
    let p ← p.settle 0 (.fulfilled (.object 0))
    return { s with ledger := p, heap := s.whenReady, iterator := some x }
  | .inspect =>
    let v ← operand s.iterator r
    act v s.heap >>= beginAdoption s
  | .thenable =>
    let .fulfilled (.promise id) := r | none
    let p ← p.alloc.subscribe id .forward
    return { s with ledger := p }
  | .forward =>
    let forwarded ← p.settle 1 r
    let p ← forwarded.settle (p.fresh - 1) undef
    return { s with ledger := p }
  | .report =>
    let .fulfilled (.scalar .undef) := r | none
    guard (!s.reported)
    let p ← p.settle 2 undef
    return { s with ledger := p, reported := true }

def advance (act : Datum → A → Option A) (s : Queue A) (label : Job) :
    Option (Queue A) := do
  let (task,r) :: rest := s.ledger.queue | none
  guard (task == label)
  consume act { s with ledger := { s.ledger with queue := rest } } task r

theorem advance_fifo {act : Datum → A → Option A} {s next : Queue A} {j : Job}
    (ran : advance act s j = some next) :
    ∃ r rest, s.ledger.queue = (j,r)::rest ∧
      consume act { s with ledger := { s.ledger with queue := rest } } j r = some next := by
  unfold advance at ran
  split at ran
  · rename_i task r rest eq
    by_cases same : task = j
    · subst task
      exact ⟨r,rest,eq,by simpa only [beq_self_eq_true,guard,ite_true,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def] using ran⟩
    · simp only [guard,beq_iff_eq,same,ite_false,Option.bind_eq_bind] at ran
      cases ran
  · cases ran

def schedule (generator : Bool) : List Job :=
  (if generator then [.awaitReturn] else []) ++ [.inspect,.thenable,.forward,.report]

def drain (act : Datum → A → Option A) (s : Queue A) : List Job → Option (Queue A)
  | [] => some s
  | j::js => advance act s j >>= fun next => drain act next js

inductive Runs (act : Datum → A → Option A) : Queue A → List Job → Queue A → Prop
  | nil {s} : Runs act s [] s
  | cons {s j next js final} :
      advance act s j = some next → Runs act next js final → Runs act s (j::js) final

theorem drain_iff (act : Datum → A → Option A) (s : Queue A) (js : List Job) (final : Queue A) :
    drain act s js = some final ↔ Runs act s js final := by
  induction js generalizing s with
  | nil =>
    constructor
    · intro eq
      cases Option.some.inj eq
      exact .nil
    · intro ok
      cases ok
      rfl
  | cons j js ih =>
    rw [drain]
    constructor
    · intro ok
      cases step : advance act s j with
      | none => rw [step] at ok; cases ok
      | some next =>
        rw [step] at ok
        exact .cons step ((ih next).mp ok)
    · intro ok
      cases ok with
      | cons step rest =>
        rw [step]
        exact (ih _).mpr rest

def settled (s : Ledger) (i : Nat) : Bool :=
  match s.lookup i with
  | some (.settled (.fulfilled _)) => true
  | _ => false

def Queue.complete (s : Queue A) : Bool :=
  s.reported && s.ledger.queue.isEmpty && s.ledger.unhandled.isEmpty &&
    (List.range s.ledger.fresh).all (settled s.ledger)

def publish (act : Datum → A → Option A) (gen : Bool) (x : Datum) (h ready : A) : Option A := do
  let start ← launch gen x h ready
  let finish ← drain act start (schedule gen)
  guard finish.complete
  return finish.heap

def Delivery (act : Datum → A → Option A) (gen : Bool) (x : Datum) (h ready final : A) : Prop :=
  ∃ start finish, launch gen x h ready = some start ∧ Runs act start (schedule gen) finish ∧
    finish.complete = true ∧ finish.heap = final

end JsProof.Test262.AsyncElements
