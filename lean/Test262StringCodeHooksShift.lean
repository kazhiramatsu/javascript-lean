import Test262StringCodeUnits
import Test262StringCodeAlias
import Test262StringSplitOrderTerms
import ObjectCompoundBinary

/-! A caught throw from object >>> 0 happens before any conversion
of the right operand. Derive the full binary-operator effect for every
choice of primitive numeric and arithmetic functions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodeHooks
open Objects
open StringSplitOrder (Methods ops)
open StringScripts (World State)
open Values (Text)

def arithmetic (ms : Methods) (numeric : Objects.Value → Option (Objects.Completion Objects.Value))
    (compute : Compound.Binary → Objects.Value → Objects.Value → Option (Objects.Completion Objects.Value)) :
    Compound.Arithmetic State :=
  ⟨(ops ms).conversion,(ops ms).toPrimitive,numeric,compute⟩

def first (ms : Methods) (h : World) (v : Objects.Value) :=
  Conversion.Exotic.run (ops ms).conversion (ops ms).toPrimitive h (some .number) v

inductive Caught where
  | text (value : Text) | typeError
  deriving Repr, Lean.ToExpr

def shift (ms : Methods) (h : World) (v : Objects.Value) (want : Caught) : Option World :=
  match first ms h v,want with
  | some (.throwValue (.primitive (.text s)),t),.text expected =>
    if s = expected then some t else none
  | some (.typeError,t),.typeError => some t
  | _,_ => none

def zero := Objects.Value.primitive (.number .posZero)

def Caught.result : Caught → Objects.Completion Objects.Value
  | .text s => .throwValue (.primitive (.text s))
  | .typeError => .typeError

def Caught.test : Caught → Prop
  | .text s => (!Harness.strict (.text s) (.text s)) = false
  | .typeError => MethodFacts.Instance 4 2 true

def Shifted (ms : Methods) (h : World) (v : Objects.Value) (want : Caught) (t : World) :=
  Conversion.Exotic.Converts (ops ms).conversion (ops ms).toPrimitive h (some .number) v
    (want.result,t) ∧ want.test ∧
    ∀ numeric compute, Compound.Calculated (arithmetic ms numeric compute)
      .ushr h v zero (want.result,t)

theorem shifted (ok : shift ms h v want = some t) : Shifted ms h v want t := by
  unfold shift at ok
  split at ok
  next s u expected hit =>
    split at ok
    next same =>
      cases same
      cases ok
      have abrupt := Conversion.Exotic.run_iff.mp hit
      refine ⟨abrupt,?_,fun _ _ => .leftThrow (.thrown abrupt)⟩
      change (!decide (Values.Datum.text s = .text s)) = false
      rw [decide_eq_true rfl]
      rfl
    next => cases ok
  next u hit =>
    cases ok
    have abrupt := Conversion.Exotic.run_iff.mp hit
    exact ⟨abrupt,MethodFacts.native_instance,fun _ _ => .leftError (.failed abrupt)⟩
  next => cases ok

end JsProof.Test262.StringCodeHooks
