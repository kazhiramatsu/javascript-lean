import Test262MathHalfRun
import Test262RuntimeLex
import Test262Source

/-!
Read both the Math method and the helper field from the original source. Keep the complete array callback, including the indexing variable and the diagnostic operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathHalf
open JsProof.Values JsProof.Objects
open DataViews (SmallFloat)
open ByteConversions (Table Column Field Row atIndex)

open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

def lex (body : String) : JsProof.Result Tokens :=
  let input := bytes body
  match Runtime.Lex.scan false (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "math-narrow" "unsupported token"

def take : List Lexeme → Tokens → Option Tokens
  | [],rest => some rest
  | a::as,t::ts => if a = t.lexeme then take as ts else none
  | _,_ => none

def column : String → Option Field
  | "Float16" => some .float16
  | "Float32" => some .float32
  | _ => none

def method : String → Option SmallFloat
  | "f16round" => some .half
  | "fround" => some .single
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let ⟨.word fieldName,_⟩::t ← take [.word "var",.word "values",.eq,.word "byteConversionValues",
    .dot,.word "values",.semi,.word "var",.word "expectedValues",.eq,.word "byteConversionValues",
    .dot,.word "expected",.dot] ts | none
  let f ← column fieldName
  let ⟨.word key,_⟩::t ← take [.semi,.word "values",.dot,.word "forEach",.lp,.word "function",
    .lp,.word "value",.comma,.word "i",.rp,.lc,.word "var",.word "expected",.eq,
    .word "expectedValues",.lb,.word "i",.rb,.semi,.word "var",.word "result",.eq,
    .word "Math",.dot] t | none
  let fmt ← method key
  let ⟨.str label,_⟩::t ← take [.lp,.word "value",.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "result",.comma,.word "expected",.comma] t | none
  let [] ← take [.plus,.word "value",.rp,.semi,.rc,.rp,.semi] t | none
  return ⟨fmt,f,label⟩

end JsProof.Test262.MathHalf
