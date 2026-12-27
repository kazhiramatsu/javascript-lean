import Test262AsyncFromHelpersEffects

/-!
The two custom constructors, an ordinary Error, a plain object and
the intrinsic TypeError use separate realm identities. A matching name
is insufficient. All payloads here are native or plain values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (Event Request Payload Iterator Generator Step)

inductive Constructor where
  | typeError
  | catchError
  | reject
  | error
  | object
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Loop where
  | empty
  | exit (counted : Bool)
  | trap (expected : Values.Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Scenario where
  | loop (behavior : Loop)
  | direct (ctor : Constructor)
  | resumed (ctor : Constructor) (arg : Option Payload)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Counter where
  | watch
  | iterations
  deriving Repr, DecidableEq, Lean.ToExpr

structure Comparison where
  key : Counter
  expected : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  g : Generator
  watch : Watch
  saved : Option Constructor
  injected : Option Constructor
  scenario : Scenario
  comparisons : List Comparison
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.constructor (p : Program) : Async.Value → Option Constructor
  | .object 0 => p.saved
  | .object 1 => p.injected
  | .object 2 | .object 3 | .object 4 => some .typeError
  | _ => none

inductive Probe where
  | constructor (actual : Option Constructor) (expected : Constructor)
  | rejection (actual expected : Async.Value)
  | count (key : Counter) (actual : Option Nat) (expected : Nat)
  | caught (value : Bool)
  | done (value : Bool)
  | terminal (actual : Async.Value)
  deriving Repr, DecidableEq

def Probe.ok : Probe → Bool
  | .constructor actual expected => decide (actual = some expected)
  | .rejection x y => x.same y
  | .count _ actual expected => decide (actual = some expected)
  | .caught b | .done b => b
  | .terminal x => x.same (.scalar .undef)

def Probe.Good : Probe → Prop
  | .constructor actual expected => actual = some expected
  | .rejection x y => x = y
  | .count _ actual expected => actual = some expected
  | .caught b | .done b => b = true
  | .terminal x => x = .scalar .undef

theorem Probe.ok_iff (probe : Probe) : probe.ok = true ↔ probe.Good := by
  cases probe with
  | terminal x => exact x.same_iff _
  | rejection x y => exact x.same_iff y
  | count | constructor => exact decide_eq_true_iff
  | _ => exact Iff.rfl

def Comparison.goal (c : Comparison) : Probe := .count c.key (some c.expected) c.expected

def Program.expected (p : Program) : List Probe :=
  let counts := p.comparisons.map Comparison.goal
  match p.scenario with
  | .loop (.trap text) =>
    let v := Async.Value.scalar (.text text)
    [.rejection v v] ++ counts ++ [.caught true]
  | .loop _ => counts
  | .direct ctor => [.constructor (some ctor) ctor] ++ counts
  | .resumed ctor _ =>
    [.constructor (some ctor) ctor] ++ counts ++ [.done true,.terminal (.scalar .undef)]

def first : Request := ⟨.next,none⟩
def exitLoop : Request := ⟨.leave,none⟩

def Program.requests (p : Program) : List Request :=
  match p.scenario with
  | .loop (.exit _) => [first,exitLoop]
  | .resumed _ arg => [first,⟨.raise,arg⟩,first]
  | _ => [first]

/-- Direct for-await-of calls pass no arguments. The client's loop jobs
    perform the outer Await. Delegated calls instead use advance. -/
def pull (iter : Iterator) : Step :=
  (AsyncFromSync.adapter iter first).prepend [.get .next]

def Program.plan (p : Program) : List Step :=
  match p.scenario with
  | .loop (.exit _) => [pull p.g.iter,AsyncFromSync.adapter p.g.iter exitLoop]
  | .loop _ => [pull p.g.iter]
  | _ => AsyncFromSync.plan p.g .suspendedStart p.requests

abbrev Reply := AsyncFromSync.Result

def completed (p : Program) (ctor : Constructor) (reason : Payload) : Bool :=
  decide (p.constructor reason.value = some ctor)

def replies (p : Program) : Scenario → List Reply → Bool
  | .loop .empty, [.item _ true] => true
  | .loop (.exit _), [.item _ false,.item _ true] => true
  | .loop (.trap t), [.reject (.text u)] => decide (u = t)
  | .direct c, [.reject e] => completed p c e
  | .resumed c _, [.item _ false,.reject e,.item .undef true] => completed p c e
  | _, _ => false

theorem omitted_next (record : AsyncFromSync.Record) (iter : Iterator)
    (h : iter.next = .object record) :
    (pull iter).events = [.get .next,.call first] ++
      (AsyncFromSync.continuation iter first record).events ∧ argumentsLength first = 0 := by
  rw [pull,first,AsyncFromSync.next_forward iter none record h]
  exact ⟨rfl,rfl⟩

theorem omitted_return (record : AsyncFromSync.Record) (iter : Iterator)
    (h : iter.leave = .object record) :
    (AsyncFromSync.adapter iter exitLoop).events = [.get .leave,.call exitLoop] ++
      (AsyncFromSync.continuation iter exitLoop record).events ∧ argumentsLength exitLoop = 0 := by
  rw [exitLoop,AsyncFromSync.return_forward iter none record h]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncFromHelpers
