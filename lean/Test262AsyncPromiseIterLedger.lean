import Test262AsyncPromiseIterIterator

/-!
ECMA-262 (2025) §§27.2.1, 27.2.4.1–27.2.4.5. Early failures reject a
fresh capability before the two explicit subscriptions. On native text
input each iterated string value schedules its own fulfillment reaction.
The empty race creates no settlement. No thenable or species overrides.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

/-- Fresh object identities inhabit the object tags, separate from the
test error constructor, primitives and all promise identities. -/
def Failure.value : Failure → Async.Value
  | .typeError => .object 0
  | .emptyAggregate => .object 1
  | .saved => .testError 0
  | .fresh => .testError 1

def Failure.className : Failure → ClassName
  | .typeError => .typeError
  | .emptyAggregate => .aggregateError
  | .saved | .fresh => .testError

def undef : Async.Outcome := .fulfilled (.scalar .undef)
def arrayResult : Async.Outcome := .fulfilled (.object 2)
def assertionFailure : Async.Outcome := .rejected (.testError 2)

def failure : Async.Outcome → Option Failure
  | .rejected (.object 0) => some .typeError
  | .rejected (.object 1) => some .emptyAggregate
  | .rejected (.testError 0) => some .saved
  | .rejected (.testError 1) => some .fresh
  | _ => none

theorem failure_roundtrip (e : Failure) : failure (.rejected e.value) = some e := by
  cases e <;> rfl

theorem reason_injective {e f : Failure} (same : e.value = f.value) : e = f :=
  Option.some.inj ((failure_roundtrip e).symm.trans
    ((congrArg (fun v => failure (.rejected v)) same).trans (failure_roundtrip f)))

inductive Work where
  | element (index total discarded : Nat)
  | inspect
  | report
  deriving Repr, DecidableEq

abbrev Ledger := Async.State Work

/-- Allocate stable names for the aggregate and both then results.
Allocating the names early has no observable effect in this fragment. -/
def reserved : Ledger := ({} : Ledger).alloc.alloc.alloc

def send (s : Ledger) (index total : Nat) (x : Text) : Option Ledger := do
  let id := s.fresh
  let derived := s.alloc.fresh
  let ready ← s.alloc.alloc.settle id (.fulfilled (.scalar (.text x)))
  ready.subscribe id (.element index total derived)

def sendAll (s : Ledger) (index total : Nat) : List Text → Option Ledger
  | [] => some s
  | x::xs => do sendAll (← send s index total x) (index+1) total xs

def prepareAggregate (op : Op) : Except Failure (List Text) → Option Ledger
  | .error e => reserved.settle 0 (.rejected e.value)
  | .ok [] =>
    match op with
    | .race => some reserved
    | .any => reserved.settle 0 (.rejected Failure.emptyAggregate.value)
    | .all | .allSettled => reserved.settle 0 arrayResult
  | .ok (x::xs) => sendAll reserved 0 (xs.length+1) (x::xs)

def listen (s : Ledger) : Option Ledger := do
  let s ← s.subscribe 0 .inspect
  s.subscribe 1 .report

inductive Verdict where
  | verified
  | complaint
  | assertion
  deriving Repr, DecidableEq

structure Batch where
  ledger : Ledger
  received : List Text := []
  inspected : Option Async.Outcome := none
  verdict : Option Verdict := none
  notices : List Bool := []
  deriving Repr

def launch (op : Op) (items : Except Failure (List Text)) : Option Batch := do
  let s ← prepareAggregate op items
  return {ledger := ← listen s}

/-- Native capability creation succeeded. Failure to get or advance the
iterator invokes Reject and still returns the aggregate promise. The
optional enclosing catch receives no thrown value from that normal return. -/
structure Synchronous where
  ledger : Ledger
  completion : Except Failure Nat

def invoke (op : Op) (a : Attempt) : Option Synchronous := do
  let s ← prepareAggregate op a.result
  return ⟨s,.ok 0⟩

/-- A catch observes only a thrown synchronous completion. Unsupported
calls remain none. A synchronous failure notification cannot certify success. -/
def continueCall (catches : Bool) (c : Synchronous) : Option Batch := do
  match c.completion with
  | .ok id =>
    guard (id == 0)
    return {ledger := ← listen c.ledger}
  | .error _ =>
    guard catches
    return {ledger := c.ledger, notices := [false]}

def File.start (f : File) (a : Attempt) : Option Batch := do
  continueCall f.catches (← invoke f.op a)

theorem catch_synchronous (s : Ledger) (e : Failure) :
    continueCall true ⟨s,.error e⟩ = some {ledger := s, notices := [false]} ∧
    continueCall false ⟨s,.error e⟩ = none := ⟨rfl,rfl⟩

theorem File.start_eq (f : File) (a : Attempt) :
    f.start a = launch f.op a.result := by
  unfold start invoke launch
  cases prepareAggregate f.op a.result <;> rfl

theorem File.returned {f : File} {a : Attempt} {b : Batch} (ran : f.start a = some b) :
    ∃ s, invoke f.op a = some ⟨s,.ok 0⟩ ∧ listen s = some b.ledger ∧
      b.inspected = none ∧ b.verdict = none ∧ b.notices = [] := by
  unfold start at ran
  obtain ⟨reply,got,ran⟩ := bindSome ran
  unfold invoke at got
  obtain ⟨s,prepared,done⟩ := bindSome got
  cases done
  change (listen s >>= _) = some b at ran
  obtain ⟨_,observing,done⟩ := bindSome ran
  cases done
  exact ⟨s,by unfold invoke; rw [prepared]; rfl,observing,rfl,rfl,rfl⟩

def countEvent (event : Event) : Trace → Nat
  | [] => 0
  | k :: rest => if k == event then countEvent event rest + 1 else countEvent event rest

/-- The supported instance and direct prototype tests coincide on these
three intrinsic or harness error classes. The identity test distinguishes
a saved error from an otherwise indistinguishable fresh Test262Error. -/
def Test.inspect (log : Trace) (received : List Text) (r : Async.Outcome) : Test → Option Bool
  | .calls n => some (countEvent .increment log == n)
  | .returns n => some (countEvent .returned log == n)
  | .instanceOf true name => some (name == .testError)
  | .instanceOf false name | .prototype name =>
    some ((failure r).any fun e => e.className == name)
  | .identity => some (failure r == some .saved)
  | .errorsLength n =>
    if failure r == some .emptyAggregate then some (n == 0) else none
  | .length n =>
    match r with
    | .fulfilled (.object 2) => some (received.length == n)
    | .fulfilled (.scalar (.text xs)) => some (xs.length == n)
    | _ => none
  | .text expected =>
    match r with
    | .fulfilled (.scalar x) => some (Harness.same x (.text expected))
    | _ => some false

theorem identity_iff (e : Failure) (log : Trace) (xs : List Text) :
    Test.inspect log xs (.rejected e.value) .identity = some true ↔ e = .saved := by
  cases e <;> simp [Test.inspect,failure,Failure.value]

def verify (log : Trace) (received : List Text) (r : Async.Outcome) :
    List Test → Option Verdict
  | [] => some .verified
  | t::ts => do
    if ← t.inspect log received r then verify log received r ts else return .assertion

def Listener.evaluate (log : Trace) (received : List Text) (r : Async.Outcome) :
    Listener → Option Verdict
  | .failHost => some .complaint
  | .verify t ts => AsyncPromiseIter.verify log received r (t::ts)

def File.callback (f : File) (r : Async.Outcome) : Listener :=
  if r.isRejection then f.rejected else f.fulfilled

theorem verify_iff (log : Trace) (received : List Text) (r : Async.Outcome) (tests : List Test) :
    verify log received r tests = some .verified ↔
    ∀ t ∈ tests, t.inspect log received r = some true := by
  induction tests with
  | nil => exact ⟨fun _ _ x => (nomatch x),fun _ => rfl⟩
  | cons t ts ih =>
    constructor
    · intro ok
      rw [verify] at ok
      obtain ⟨answer,checked,ok⟩ := bindSome ok
      cases answer with
      | false => cases ok
      | true =>
        intro item hit
        cases hit with
        | head => exact checked
        | tail _ hit => exact ih.mp ok _ hit
    · intro all
      have yes := all t (.head _)
      have rest := ih.mpr (fun item hit => all item (.tail _ hit))
      rw [verify,yes]
      exact rest

theorem listener_iff (l : Listener) (log : Trace) (received : List Text) (r : Async.Outcome) :
    l.evaluate log received r = some .verified ↔
    ∃ first rest, l = .verify first rest ∧
      ∀ t ∈ first :: rest, t.inspect log received r = some true := by
  cases l with
  | failHost =>
    constructor
    · intro h; cases h
    · rintro ⟨_,_,eq,_⟩; cases eq
  | verify first rest =>
    constructor
    · intro h; exact ⟨first,rest,rfl,(verify_iff _ _ _ _).mp h⟩
    · rintro ⟨a,b,h,result⟩; cases h; exact (verify_iff _ _ _ _).mpr result

end JsProof.Test262.AsyncPromiseIter
