import FlowPrimitive
import Test262StringInteger

/-!
Pure cases of IsLooselyEqual (§7.2.13). A Boolean operand becomes a
Number. A BigInt compared with a string uses the integer grammar. A
BigInt compared with a Number uses the exact number of binary64 units.
The source realm has no host objects with [[IsHTMLDDA]].
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Loose
open Test262

def normalize : Val → Val
  | .primitive (.flag b) => num (if b then 1 else 0)
  | v => v

def comparePrimitive (x y : Val) : Option Bool :=
  match normalize x, normalize y with
  | .object _,_ | _,.object _ => none
  | .primitive (.text s),.primitive (.number n)
  | .primitive (.number n),.primitive (.text s) =>
    (NumericText.toNumber s).map (Values.Number.strictEqual n)
  | .primitive (.text s),.primitive (.big i)
  | .primitive (.big i),.primitive (.text s) => some (decide (BigIntText.parse s = some i))
  | .primitive (.big i),.primitive (.number n)
  | .primitive (.number n),.primitive (.big i) =>
    some (decide (NumberOps.numerator (.number n) = some (i * (NumberOps.scale : Int))))
  | .primitive .undef,.primitive .null | .primitive .null,.primitive .undef => some true
  | a,b => some (strictEqual a b)

def immediate : Val → Val → Option Bool
  | .object i,.object j => some (decide (i = j))
  | .object _,.primitive .null | .object _,.primitive .undef
  | .primitive .null,.object _ | .primitive .undef,.object _ => some false
  | a,b => comparePrimitive a b

def result (invert : Bool) (x y : Val) : Option (Exit Val) :=
  (immediate x y).map fun yes => .ok (flag (yes != invert))

theorem integer_text (z : Int) (s : Values.Text) :
    immediate (big z) (text s) = some true ↔ BigIntText.Literal s z := by
  change some (decide (BigIntText.parse s = some z)) = some true ↔ _
  rw [Option.some.injEq,decide_eq_true_eq,BigIntText.parse_iff]

theorem integer_number (z : Int) (n : Values.Number) :
    immediate (big z) (number n) = some true ↔ NumberOps.Exact (.number n) z := by
  change some (decide (NumberOps.numerator (.number n) =
    some (z * (NumberOps.scale : Int)))) = some true ↔ _
  rw [Option.some.injEq,decide_eq_true_eq]
  rfl

end JsProof.Flow.Loose
