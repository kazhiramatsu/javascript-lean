import ObjectStringNormalize
import ObjectStringEntrance

/-! Consequences of ECMA-402 (2025) CompareStrings and the default
String.prototype.localeCompare invocation. A fresh Collator is allowed
on every call. This partial contract deliberately cannot fix a locale,
a sign for unequal strings or the magnitude of a nonzero result. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Collation
open Values (Text Number)
open Normalization (Normalized normalize normalized)

/-- Identical strings use reflexivity. Distinguishable strings may be
related by a common canonical decomposition, without compatibility
mappings. -/
def Equivalent (x y : Text) : Prop :=
  x = y ∨ ∃ d, Normalized .nfd x d ∧ Normalized .nfd y d

def equal (x y : Text) : Bool :=
  if x = y then true else
    match normalize 32 .nfd x,normalize 32 .nfd y with
    | some d,some e => decide (d = e)
    | _,_ => false

theorem equivalent (ok : equal x y = true) : Equivalent x y := by
  unfold equal at ok
  split at ok
  next same => exact .inl same
  split at ok
  next d e left right =>
    cases of_decide_eq_true ok
    exact .inr ⟨d,normalized left,normalized right⟩
  next => cases ok

/-- Only the zero case of the consistent comparator is needed by the
strict equality tests. Distinct canonically equivalent strings require
positive zero. Identical strings can use either sign here. -/
structure Collator where
  compare : Text → Text → Number
  reflexive : ∀ x, (compare x x).strictEqual (.ofNat 0) = true
  canonical : ∀ x y d, x ≠ y → Normalized .nfd x d → Normalized .nfd y d →
    compare x y = .posZero

theorem Equivalent.zero (ok : Equivalent x y) (c : Collator) :
    (c.compare x y).strictEqual (.ofNat 0) = true := by
  if eq : x = y then
    cases eq
    exact c.reflexive _
  else
    obtain ⟨d,left,right⟩ := ok.resolve_left eq
    rw [c.canonical _ _ _ eq left right]
    rfl

variable {S : Type} {ops : Ops S} {h u t : Heap S} {r arg : Value}
  {x y : Text}

def second (c : Collator) (ops : Ops S) (arg : Value) :
    Entrance.Continue S Number := fun x _ u =>
  (toText ops u arg).bind fun (res,t) =>
  match res with
  | .typeError => some (.error .typeError,t)
  | .throwValue value => some (.error (.thrown value),t)
  | .normal y => some (.ok (c.compare x y),t)

def run (c : Collator) (ops : Ops S) (h : Heap S) (r arg : Value) :=
  Entrance.execute ops h r none (second c ops arg)

structure Operands (ops : Ops S) (h : Heap S) (r arg : Value)
    (x y : Text) (u t : Heap S) : Prop where
  required : nullish r = false
  receiver : Coerced ops h r .string ops.codec.asText (.normal x,u)
  argument : Coerced ops u arg .string ops.codec.asText (.normal y,t)

theorem Operands.executes (steps : Operands ops h r arg x y u t) (c : Collator) :
    run c ops h r arg = some (.ok (c.compare x y),t) := by
  unfold run Entrance.execute Entrance.run
  rw [steps.required]
  change (toText ops h r >>= _ >>= _) = _
  rw [show toText ops h r = some (.normal x,u) from coerce_iff.mpr steps.receiver]
  change (toText ops u arg >>= _) = _
  rw [show toText ops u arg = some (.normal y,t) from coerce_iff.mpr steps.argument]
  rfl

end JsProof.Objects.Strings.Collation
