import Test262AnnexEscapeCall
import Test262BigIntWidthInputs
import Test262NumberSurfaceConstants
import Test262Lex
import Test262Reflexivity

/-!
The original list of arguments is distinct from the defaulted first value. Numeric input comes from unmodified global bindings or literals. Both signs of zero produce the same canonical string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeScalar
open JsProof.Values (Text Datum Number)
open JsProof.Objects
open AnnexEscape (Native Call check check_iff deny)
open GeneratorMeta (V key num ascii unpack repack)

inductive Argument where
  | omitted | undef | null | flag (b : Bool)
  | zero (negative : Bool) | one | nan | pos | neg
  | big (negative : Bool)
  deriving Repr, Lean.ToExpr

def Argument.datum : Argument → Datum
  | .omitted | .undef => .undef
  | .null => .null
  | .flag b => .flag b
  | .zero false => .number .posZero
  | .zero true => .number Number.posZero.negate
  | .one => .number (.ofNat 1)
  | .nan => .number .nan
  | .pos => .number NumberSurface.Constant.positive.value
  | .neg => .number NumberSurface.Constant.negative.value
  | .big negative => .big (if negative then -1 else 1)

def Argument.args : Argument → List V
  | .omitted => []
  | a => [.primitive a.datum]

theorem argument (a : Argument) : a.args.head?.getD .undef = .primitive a.datum := by
  cases a <;> rfl

def constant (name : String) (v : V) : Key × Descriptor :=
  (key name,.data v false false false)

def number : Object :=
  {properties := [constant NumberSurface.Constant.positive.name (.primitive Argument.pos.datum),
     constant NumberSurface.Constant.negative.name (.primitive Argument.neg.datum)]}
def realm : Heap Unit :=
  ⟨[{properties := [
    constant "undefined" .undef,constant "NaN" (.primitive Argument.nan.datum),
    (key "Number",.data (.object 1) true false true)]},number],()⟩

def Read (id : Nat) (s : String) (v : V) :=
  Get deny realm id (key s) (.object id) 1 (.normal v,realm)

def Resolves : Argument → Prop
  | .undef => Read 0 "undefined" .undef
  | .nan => Read 0 "NaN" (.primitive Argument.nan.datum)
  | .pos => Read 0 "Number" (.object 1) ∧ Read 1 "POSITIVE_INFINITY" (.primitive Argument.pos.datum)
  | .neg => Read 0 "Number" (.object 1) ∧ Read 1 "NEGATIVE_INFINITY" (.primitive Argument.neg.datum)
  | .zero true => Number.posZero.negate = Number.negZero
  | _ => True

theorem resolves (a : Argument) : Resolves a := by
  cases a with
  | undef | nan => exact get_iff.mpr rfl
  | pos | neg => exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩
  | zero negative => cases negative
                     · trivial
                     · rfl
  | _ => trivial

def codec : Strings.Codec := ⟨NumberText.render,BigIntWidth.decimal,NumericText.toNumber⟩
def flat : Strings.Ops Unit where
  codec := codec
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none

def Argument.display : Argument → Text
  | .omitted | .undef => ascii "undefined"
  | .null => ascii "null"
  | .flag true => ascii "true"
  | .flag false => ascii "false"
  | .zero _ => ascii "0"
  | .one | .big false => ascii "1"
  | .big true => ascii "-1"
  | .nan => ascii "NaN"
  | .pos => ascii "Infinity"
  | .neg => ascii "-Infinity"

theorem coerced (a : Argument) (h : Heap Unit) :
    Strings.Coerced flat h (a.args.head?.getD .undef) .string codec.asText (.normal a.display,h) := by
  rw [argument]
  apply Strings.Coerced.value (Conversion.Exotic.run_iff.mp rfl)
  cases a with
  | zero b | flag b | big b => cases b <;> kernel_rfl
  | _ => kernel_rfl

theorem signed_zero :
    (Argument.zero false).datum ≠ (Argument.zero true).datum ∧
    (Argument.zero false).display = (Argument.zero true).display :=
  ⟨by decide,rfl⟩

end JsProof.Test262.AnnexEscapeScalar
