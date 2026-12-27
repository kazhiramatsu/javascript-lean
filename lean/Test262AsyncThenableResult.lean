import Test262AsyncThenableRegister

/-!
Observe the actual array entry at its original position. Promise.allSettled
uses records with a status and exactly one own payload field. The supported
promiseHelper.js clauses keep presence tests separate from reads. Error
array payloads remain indexed even when a response arrives out of order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Async (Outcome)
open PromiseMethod (number successive)

def statusText : Bool → Async.Value
  | false => .scalar (.text [102,117,108,102,105,108,108,101,100])
  | true => .scalar (.text [114,101,106,101,99,116,101,100])

structure Settlement where
  status : Async.Value
  value : Option Async.Value
  reason : Option Async.Value

def settlement : Outcome → Settlement
  | .fulfilled v => ⟨statusText false,some v,none⟩
  | .rejected v => ⟨statusText true,none,some v⟩

def Settlement.read (v : Settlement) : Field → Async.Value
  | .status => v.status
  | .value => v.value.getD Async.undef
  | .reason => v.reason.getD Async.undef

def Settlement.matches (v : Settlement) : Outcome → Bool
  | .fulfilled expected =>
    v.status.same (statusText false) && v.value.isSome && v.reason.isNone &&
      (v.read .value).same expected
  | .rejected expected =>
    v.status.same (statusText true) && v.value.isNone && v.reason.isSome &&
      (v.read .reason).same expected

theorem settled_matches (actual expected : Outcome) :
    (settlement actual).matches expected = true ↔ actual = expected := by
  cases actual <;> cases expected <;>
    simp [settlement,Settlement.matches,Settlement.read,Async.Value.same_iff]

def Sample.read (op : AsyncPromiseIter.Op) (s : Sample) : Focus → Option Async.Value
  | .payload => some (PromiseMethod.value s.value)
  | .counter => some (number s.count)
  | .sequenceLength => some (number s.sequence.length)
  | .arrayLength => do
    guard (s.value == .fulfilled arrayValue)
    return number s.rows.length
  | .index i => do
    guard (op == .all && s.value == .fulfilled arrayValue)
    let .fulfilled v ← PromiseMethod.lookup i s.rows | none
    return v
  | .field i key => do
    guard (op == .allSettled && s.value == .fulfilled arrayValue)
    return (settlement (← PromiseMethod.lookup i s.rows)).read key
  | .errorsLength => do
    guard (s.value == .rejected aggregateError)
    return number s.rows.length
  | .error i => do
    guard (s.value == .rejected aggregateError)
    let .rejected v ← PromiseMethod.lookup i s.rows | none
    return v

/-- The supported checkSettledPromises call has a one-element literal
expected array. Check both shape and polarity even if the value is
undefined. Own presence and reading a property are different. -/
def Check.evaluate (op : AsyncPromiseIter.Op) (s : Sample) : Check → Option Bool
  | .aggregate => some (PromiseMethod.value s.value == aggregateError)
  | .strict expected _ => some (PromiseMethod.strictEqual (PromiseMethod.value s.value) expected)
  | .same focus expected => do return (← s.read op focus).same expected
  | .sequence => some (successive 0 s.sequence)
  | .settled expected => do
    guard (op == .allSettled && s.value == .fulfilled arrayValue)
    if s.rows.length != 1 then return false
    return (settlement (← PromiseMethod.lookup 0 s.rows)).matches expected

theorem helper_singleton (actual expected : Outcome) (n : Nat) (xs : List Async.Value) :
    let s := Sample.mk (.fulfilled arrayValue) [(0,actual)] n xs
    Check.evaluate .allSettled s (.settled expected) = some true ↔ actual = expected := by
  change some ((settlement actual).matches expected) = some true ↔ _
  rw [Option.some.injEq,settled_matches]

theorem missing_is_not_undefined :
    (settlement (.fulfilled Async.undef)).read .reason = Async.undef ∧
    (settlement (.fulfilled Async.undef)).reason = none ∧
    (settlement (.rejected Async.undef)).reason = some Async.undef ∧
    (settlement (.fulfilled Async.undef)).matches (.rejected Async.undef) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncThenable
