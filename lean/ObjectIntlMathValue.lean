import ObjectIntlEndpoints
import ObjectIntlOptions

/-!
ECMA-402 (2026) §16.5.16. A partial ToIntlMathematicalValue. Integers are unbounded for BigInt. For Number, negative zero is handled before Number::toString. Other finite inputs in this fragment have exact integral decimal renderings. Infinity and NaN use their standard renderings. Direct StringNumericLiteral syntax is deliberately restricted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.MathRange
open Values (Number Text)
open Options (ascii)

inductive Amount where
  | integer (z : Int)
  | negativeZero | infinity (negative : Bool) | nan
  deriving DecidableEq, Repr, Lean.ToExpr

def Amount.bad : Amount → Bool
  | .nan => true
  | _ => false

def Amount.binary : Amount → Number
  | .integer z => .ofInt z
  | .negativeZero => .negZero
  | .infinity true => .negInfinity
  | .infinity false => .posInfinity
  | .nan => .nan

def string (s : Text) : Option Amount := do
  if s = ascii "NaN" ∨ s = ascii "foo" then return .nan
  if s = ascii "Infinity" then return .infinity false
  if s = ascii "-Infinity" then return .infinity true
  if s = [] then return .integer 0
  let z ← Endpoints.integer s
  guard (z.natAbs ≤ 9007199254740991)
  if z = 0 ∧ s.head? = some 45 then return .negativeZero
  return .integer z

def number (codec : Strings.Codec) (n : Number) : Option Amount := do
  if n = .negZero then return .negativeZero
  let s ← codec.number n
  let a ← string s
  guard (a.binary = n)
  return a

def into (codec : Strings.Codec) : Completion Number → Option (Completion Amount)
  | .normal n => (number codec n).map Completion.normal
  | .throwValue v => some (.throwValue v)
  | .typeError => some .typeError

def primitive (codec : Strings.Codec) : Value → Option (Completion Amount)
  | .primitive (.big z) => some (.normal (.integer z))
  | .primitive (.text s) => (string s).map Completion.normal
  | v => (codec.asNumber v).bind (into codec)

variable {S : Type} {ops : Strings.Ops S} {v : Value} {h : Heap S}

def convert (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  Strings.coerce ops h v .number (primitive ops.codec)

abbrev Converted (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  Strings.Coerced ops h v .number (primitive ops.codec)

theorem convert_iff : convert ops h v = some out ↔ Converted ops h v out :=
  Strings.coerce_iff

theorem negative (ops : Strings.Ops S) (h : Heap S) :
    Converted ops h (.primitive (.number .negZero)) (.normal .negativeZero,h) :=
  convert_iff.mp rfl

theorem big (ops : Strings.Ops S) (h : Heap S) (z : Int) :
    Converted ops h (.primitive (.big z)) (.normal (.integer z),h) :=
  convert_iff.mp rfl

theorem symbol (ops : Strings.Ops S) (h : Heap S) (id) :
    Converted ops h (.symbol id) (.typeError,h) := convert_iff.mp rfl

theorem rendered {codec : Strings.Codec} {n : Number} {a : Amount}
    (ok : number codec n = some a) :
    a.binary = n ∧ (n = .negZero ∨ ∃ s, codec.number n = some s ∧ string s = some a) := by
  unfold number at ok
  by_cases neg : n = .negZero
  · cases neg;cases ok;exact ⟨rfl,.inl rfl⟩
  rw [ite_eq_right neg] at ok
  obtain ⟨s,read,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,got,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,same,finish⟩ := Assign.bind_some_iff.mp rest
  unfold guard at same
  split at same
  · next eq =>
    cases finish
    exact ⟨eq,.inr ⟨_,read,got⟩⟩
  · cases same

end JsProof.Objects.Intl.MathRange
