import ObjectIntlSignLocale
import ObjectIntlExponentCompute

/-!
A finite source vocabulary, with the decimal represented exactly after
the binary64 round trip. The same rational exponent and rounding rules
are used for all entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Exponent
open Values (Text Number)
open Options (ascii)

inductive Sample where
  | millionths | thousandths | hundredths | tenths | units | tens | thousands | mixed
  deriving Repr, Lean.ToExpr, DecidableEq

def Sample.text : Sample → String
  | .millionths => "0.000345"
  | .thousandths => "0.345"
  | .hundredths => "3.45"
  | .tenths => "34.5"
  | .units => "543"
  | .tens => "5430"
  | .thousands => "543000"
  | .mixed => "543211.1"

def Sample.decimal : Sample → Round.Decimal
  | .millionths => ⟨false,345,6⟩
  | .thousandths => ⟨false,345,3⟩
  | .hundredths => ⟨false,345,2⟩
  | .tenths => ⟨false,345,1⟩
  | .units => ⟨false,543,0⟩
  | .tens => ⟨false,5430,0⟩
  | .thousands => ⟨false,543000,0⟩
  | .mixed => ⟨false,5432111,1⟩

def Sample.bits : Sample → Fin (Values.Binary64.infinity+1)
  | .millionths => ⟨0x3f369c23b7952d23,by decide⟩
  | .thousandths => ⟨0x3fd6147ae147ae14,by decide⟩
  | .hundredths => ⟨0x400b99999999999a,by decide⟩
  | .tenths => ⟨0x4041400000000000,by decide⟩
  | .units => ⟨0x4080f80000000000,by decide⟩
  | .tens => ⟨0x40b5360000000000,by decide⟩
  | .thousands => ⟨0x4120923000000000,by decide⟩
  | .mixed => ⟨0x412093d633333333,by decide⟩

def Sample.number (s : Sample) := Number.signed false s.bits

theorem Sample.exact (s : Sample) : Round.Exact (ascii s.text) s.decimal := by
  apply Round.parsed
  cases s <;> rfl

inductive Input where
  | finite (n : Sample)
  | infinity (minus : Bool)
  | nan
  deriving Repr, Lean.ToExpr, DecidableEq

def arguments : List Input := [
  .finite .millionths,.finite .thousandths,.finite .hundredths,.finite .tenths,
  .finite .units,.finite .tens,.finite .thousands,.finite .mixed,.infinity true,.infinity false,.nan]

def Input.number : Input → Number
  | .finite n => n.number
  | .infinity b => Sign.withSign b .posInfinity
  | .nan => .nan

def Input.label : Input → Text
  | .finite n => ascii n.text
  | .infinity b => Round.signed b (ascii "Infinity")
  | .nan => ascii "NaN"

end JsProof.Objects.Intl.Exponent
