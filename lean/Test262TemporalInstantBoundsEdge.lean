import Test262TemporalInstantInput
import ObjectGlobalBindingRules
import NumberArithmetic

/-!
A bound is read from the source. The neighboring value comes from BigInt addition or rounded binary64 addition with the appropriate sign. Check that it is exactly one input unit farther out. The string operand takes a separate ISO conversion path.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)

inductive Side where
  | lower | upper
  deriving Lean.ToExpr

def signed (s : Side) (n : Nat) : Int :=
  match s with
  | .lower => -(n : Int)
  | .upper => n

def clock (s : Side) (n : Nat) : Number :=
  match s with
  | .lower => (Number.ofNat n).negate
  | .upper => Number.ofNat n

def literal (e : Entry) (n : Nat) : V :=
  match e with
  | .millis => .primitive (.number (.ofNat n))
  | _ => .primitive (.big n)

def endpoint (e : Entry) (s : Side) (n : Nat) : V :=
  match e with
  | .millis => .primitive (.number (clock s n))
  | _ => .primitive (.big (signed s n))

def adjacent (e : Entry) (s : Side) (n : Nat) : Option V := do
  match e with
  | .millis =>
    let x ← Compound.BinaryArithmetic.sum (clock s n) (clock s 1)
    return .primitive (.number x)
  | _ => return .primitive (.big (signed s n + signed s 1))

def position (e : Entry) (s : Side) (n : Nat) : Int :=
  match e with
  | .millis => signed s n * 1000000
  | _ => signed s n

structure Program where
  entry : Entry
  magnitude : Nat
  lower : Text
  upper : Text
  deriving Lean.ToExpr

def Program.iso (q : Program) : Side → Text
  | .lower => q.lower
  | .upper => q.upper

def Program.atSide (q : Program) (s : Side) := position q.entry s q.magnitude

def checkSide (q : Program) (s : Side) : Bool :=
  match adjacent q.entry s q.magnitude with
  | none => false
  | some x =>
    decide (x = endpoint q.entry s (q.magnitude+1)) &&
    decide (TemporalInstantInput.run q.entry x = some (.abrupt .range)) &&
    decide (TemporalInstantInput.run q.entry (endpoint q.entry s q.magnitude) =
      some (.created (q.atSide s))) &&
    decide (Source.evaluate (.fromISO .instant (q.iso s)) = some (.instant (q.atSide s)))

def check (q : Program) :=
  decide (0 < q.magnitude) &&
  decide (q.entry = .millis → q.magnitude + 1 ≤ 2^53) &&
  checkSide q .lower && checkSide q .upper

structure VerifiedSide (q : Program) (s : Side) : Prop where
  arithmetic : adjacent q.entry s q.magnitude = some (endpoint q.entry s (q.magnitude+1))
  outside : Steps q.entry (endpoint q.entry s (q.magnitude+1)) (.abrupt .range)
  inside : Steps q.entry (endpoint q.entry s q.magnitude) (.created (q.atSide s))
  parsed : Converted (.fromISO .instant (q.iso s)) (.instant (q.atSide s))

theorem side {q s} (ok : checkSide q s = true) : VerifiedSide q s := by
  unfold checkSide at ok
  cases hit : adjacent q.entry s q.magnitude with
  | none => rw [hit] at ok; cases ok
  | some v =>
    rw [hit] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,outer⟩,inner⟩,read⟩ := ok
    exact ⟨hit,TemporalInstantInput.steps outer,TemporalInstantInput.steps inner,
      TemporalAccessor.converted read⟩

structure Checked (q : Program) : Prop where
  positive : 0 < q.magnitude
  safe : q.entry = .millis → q.magnitude + 1 ≤ 2^53
  both : ∀ s, VerifiedSide q s

theorem checked {q} (ok : check q = true) : Checked q := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_⟩
  intro s
  cases s with
  | lower => exact side ok.1.2
  | upper => exact side ok.2

end JsProof.Test262.TemporalInstantBounds
