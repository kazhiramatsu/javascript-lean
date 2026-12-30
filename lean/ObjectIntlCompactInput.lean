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
namespace JsProof.Objects.Intl.Compact
open Values (Text Number)
open Options (ascii)

inductive Sample where
  | n9 | n8 | n5 | n4 | n3 | n2 | n1 | n0 | n01 | n02
  deriving Repr, Lean.ToExpr, DecidableEq

def Sample.text : Sample → String
  | .n9 => "987654321"
  | .n8 => "98765432"
  | .n5 => "98765"
  | .n4 => "9876"
  | .n3 => "159"
  | .n2 => "15.9"
  | .n1 => "1.59"
  | .n0 => "0.159"
  | .n01 => "0.0159"
  | .n02 => "0.00159"

def Sample.decimal : Sample → Round.Decimal
  | .n9 => ⟨false,987654321,0⟩
  | .n8 => ⟨false,98765432,0⟩
  | .n5 => ⟨false,98765,0⟩
  | .n4 => ⟨false,9876,0⟩
  | .n3 => ⟨false,159,0⟩
  | .n2 => ⟨false,159,1⟩
  | .n1 => ⟨false,159,2⟩
  | .n0 => ⟨false,159,3⟩
  | .n01 => ⟨false,159,4⟩
  | .n02 => ⟨false,159,5⟩

def Sample.bits : Sample → Fin (Values.Binary64.infinity+1)
  | .n9 => ⟨0x41cd6f3458800000,by decide⟩
  | .n8 => ⟨0x41978c29e0000000,by decide⟩
  | .n5 => ⟨0x40f81cd000000000,by decide⟩
  | .n4 => ⟨0x40c34a0000000000,by decide⟩
  | .n3 => ⟨0x4063e00000000000,by decide⟩
  | .n2 => ⟨0x402fcccccccccccd,by decide⟩
  | .n1 => ⟨0x3ff970a3d70a3d71,by decide⟩
  | .n0 => ⟨0x3fc45a1cac083127,by decide⟩
  | .n01 => ⟨0x3f904816f0068db9,by decide⟩
  | .n02 => ⟨0x3f5a0cf1800a7c5b,by decide⟩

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
  .finite .n9,.finite .n8,.finite .n5,.finite .n4,.finite .n3,
  .finite .n2,.finite .n1,.finite .n0,.finite .n01,.finite .n02,
  .infinity true,.infinity false,.nan]

def Input.number : Input → Number
  | .finite n => n.number
  | .infinity b => Sign.withSign b .posInfinity
  | .nan => .nan

def Input.label : Input → Text
  | .finite n => ascii n.text
  | .infinity b => Round.signed b (ascii "Infinity")
  | .nan => ascii "NaN"

end JsProof.Objects.Intl.Compact
