import Test262PropertyHelper
import Test262DynamicActiveRequest

/-!
A strictness-aware unary evaluator distinguishes a property Reference from an already evaluated value. Delete follows the ordinary configurable descriptor operation. Conversion and signed bitwise complement use binary64. Unsupported operand domains or stringification return none.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUnary
open Values
open DynamicActive.Intrinsic (ascii noGetter)
open Objects (Heap Key)
open Objects.Assign (bind_some_iff)

abbrev Store := Heap Unit

-- One binary64 unit is 2^(-1074). Truncate the magnitude first to
-- round toward zero, then restore the sign and take Euclidean modulus.
def truncateNumber (n : Number) : Int :=
  match n.finiteUnits with
  | none => 0
  | some (neg,units) =>
    let magnitude : Int := Int.ofNat (units / 2^1074)
    if neg then -magnitude else magnitude

def signed32 (z : Int) : Int :=
  let u := z % 4294967296
  if u ≥ 2147483648 then u - 4294967296 else u

def int32 (n : Number) := signed32 (truncateNumber n)

def complement (n : Number) : Number := .ofInt (-(int32 n)-1)

theorem nonfinite {n : Number} (h : n.finiteUnits = none) :
    int32 n = 0 ∧ complement n = .ofInt (-1) := by
  unfold complement int32 truncateNumber
  rw [h]
  exact ⟨rfl,rfl⟩

theorem signed_bounds (z : Int) : -2147483648 ≤ signed32 z ∧ signed32 z < 2147483648 := by
  have lo : 0 ≤ z % 4294967296 := Int.emod_nonneg z (by decide)
  have hi : z % 4294967296 < 4294967296 := Int.emod_lt_of_pos z (by decide)
  rw [signed32]
  dsimp only
  split
  · next large =>
      constructor
      · exact Int.sub_le_sub_right large 4294967296
      · have upper := Int.sub_lt_sub_right hi 4294967296
        exact Int.lt_trans upper (by decide)
  · next small =>
      exact ⟨Int.le_trans (by decide) lo,Int.lt_of_not_ge small⟩

inductive Operator where
  | delete | discard | typeof | positive | negative | invert | logical
  deriving Repr, DecidableEq

inductive Term where
  | zero | object | property
  | unary (op : Operator) (body : Term)
  deriving Repr, DecidableEq

inductive Intermediate where
  | value (v : Objects.Value)
  | reference (target : Nat) (k : Key)
  deriving Repr

def scalar (v : Datum) := Intermediate.value (.primitive v)

def readValue (h : Store) : Intermediate → Option (Objects.Value × Store)
  | .value v => some (v,h)
  | .reference target key => do
    let (.normal v,t) ← Objects.get noGetter h target key (.object target) 3 | none
    pure (v,t)

def remove (strict : Bool) (h : Store) : Intermediate → Option (Intermediate × Store)
  | .value _ => some (scalar (.flag true),h)
  | .reference target key => do
    let (.normal result,t) ← Properties.delete h target key | none
    guard (result || !strict)
    pure (scalar (.flag result),t)

-- No callable, host exotic or proxy is present. Only literal ordinary
-- objects can be created by the admitted grammar.
def kind : Objects.Value → Text
  | .primitive .undef => ascii "undefined"
  | .primitive .null | .object _ => ascii "object"
  | .primitive (.flag _) => ascii "boolean"
  | .primitive (.number _) => ascii "number"
  | .primitive (.big _) => ascii "bigint"
  | .primitive (.text _) => ascii "string"
  | .symbol _ => ascii "symbol"

def truth : Objects.Value → Bool
  | .primitive d => d.truth
  | _ => true

def numeric : Objects.Value → Option Number
  | .primitive .undef => some .nan
  | .primitive .null | .primitive (.flag false) => some .posZero
  | .primitive (.flag true) => some (.ofNat 1)
  | .primitive (.number n) => some n
  | _ => none

def simple (v : Objects.Value) : Operator → Option Datum
  | .delete => none
  | .discard => some .undef
  | .typeof => some (.text (kind v))
  | .positive => .number <$> numeric v
  | .negative => .number <$> Number.negate <$> numeric v
  | .invert => .number <$> complement <$> numeric v
  | .logical => some (.flag (!truth v))

def applyOp (strict : Bool) (h : Store) (op : Operator) (x : Intermediate) :
    Option (Intermediate × Store) := do
  if op = .delete then return ← remove strict h x
  let (v,t) ← readValue h x
  pure (scalar (← simple v op),t)

def eval (strict : Bool) (k : Key) (h : Store) : Term → Option (Intermediate × Store)
  | .zero => some (scalar (.number .posZero),h)
  | .object =>
    let (id,t) := h.allocate {prototype := some 1}
    some (.value (.object id),t)
  | .property => some (.reference 0 k,h)
  | .unary op term => do
    let (x,t) ← eval strict k h term
    applyOp strict t op x

-- The only numeric strings produced by the supported operands are NaN
-- and the exact decimal representation of -1.
def stringify : Objects.Value → Option Text
  | .primitive .undef => some (ascii "undefined")
  | .primitive (.text t) => some t
  | .primitive (.flag b) => some (ascii (if b then "true" else "false"))
  | .primitive (.number .nan) => some (ascii "NaN")
  | .primitive (.number n) => if n = .ofInt (-1) then some (ascii "-1") else none
  | _ => none

theorem delete_configurable {h : Store} {target k o d}
    (node : h.node target = some o) (own : o.own k = some d) (ok : d.configurable = true)
    (strict : Bool) :
    remove strict h (.reference target k) =
      some (scalar (.flag true),h.setNode target (o.erase k)) ∧
    (h.setNode target (o.erase k)).node target = some (o.erase k) ∧
    (o.erase k).own k = none := by
  obtain ⟨action,after,missing⟩ := Properties.delete_present node own ok
  exact ⟨bind_some_iff.mpr ⟨_,action,rfl⟩,after,missing⟩

theorem delete_value (strict : Bool) (h : Store) (v : Objects.Value) :
    applyOp strict h .delete (.value v) = some (scalar (.flag true),h) := rfl

end JsProof.Test262.DynamicUnary
