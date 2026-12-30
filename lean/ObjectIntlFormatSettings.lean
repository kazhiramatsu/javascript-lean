import ObjectIntlFormatRequest
import Test262BigIntMethodValue
import Test262BoxedBrand

/-!
ECMA-402 16.5.16 and 20.2.1–20.3.1. Keep negative zero and
unbounded integer magnitude distinct. Factor the implementation-
dependent pure part through immutable settings and an Intl value.
The equality theorem works for *every* such implementation, without
predicting ICU data, number spellings or formatted strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Values (Text Number)


inductive Input where
  | big (z : Int)
  | number (n : Number)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Value
  | .big z => .primitive (.big z)
  | .number n => .primitive (.number n)

def Input.branded : Input → Prop
  | .big z => Test262.BigIntMethod.Branded (.direct (.primitive (.big z))) z
  | .number n => Test262.BoxedBrand.ThisValue .number [] (.primitive (.number n)) (.number n)

theorem Input.checked (x : Input) : x.branded := by
  cases x with
  | big => exact .direct
  | number => exact .direct rfl

inductive Amount where
  | integer (z : Int)
  | negativeZero | nan | infinity (negative : Bool)
  | decimal (spelling : Text)
  deriving Repr, DecidableEq

structure Resolved where
  locale : Text
  numberingSystem : Text
  deriving Repr

inductive Style where
  | decimal | percent | symbol (currency : Money)
  deriving Repr, DecidableEq

def Choice.style : Choice → Style
  | .omitted | .fixed => .decimal
  | .percent => .percent
  | .currency c => .symbol c

structure Settings where
  selected : Resolved
  style : Style
  useGrouping : Bool
  minimumInteger : Nat
  digits : Digits.Parts

structure Data where
  resolve : List Text → Resolved
  width : Money → Nat
  spelling : Number → Text
  format : Settings → Amount → Text
  safe : ∀ q v, Text.Representable (format q v)

def slots (d : Data) (r : Request) : Settings :=
  let fixed := decide (r.options = .fixed)
  ⟨d.resolve r.locales.tag.toList,r.options.style,!fixed,if fixed then 3 else 1,
    Choice.parts d.width r.options⟩

def numeric (d : Data) (n : Number) : Amount :=
  if n = .negZero then .negativeZero
  else if n.isNaN then .nan
  else if n = .negInfinity then .infinity true
  else if n = .posInfinity then .infinity false
  else .decimal (d.spelling n)

-- The format callback receives a first argument. Map supplies more.
def convert (d : Data) : Value → Option Amount
  | .primitive (.big z) => some (.integer z)
  | .primitive (.number n) => some (numeric d n)
  | _ => none

-- The two toLocaleString methods start with ThisNumberValue or
-- ThisBigIntValue. BigInt goes directly to its mathematical integer.
def direct (d : Data) : Input → Amount
  | .number n => numeric d n
  | .big z => .integer z

theorem prepared (d : Data) (x : Input) : convert d x.value = some (direct d x) := by
  cases x <;> rfl

def answer (d : Data) (r : Request) (x : Input) := d.format (slots d r) (direct d x)

theorem exact_big (d : Data) (z : Int) :
    convert d (.primitive (.big z)) = some (.integer z) := rfl

theorem negative_zero (d : Data) :
    convert d (.primitive (.number .negZero)) = some .negativeZero := rfl

end JsProof.Objects.Intl.Format
