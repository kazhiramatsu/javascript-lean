import Test262IntlDurationTimeSyntax

/-!
Parse all branches of the Float64/BigUint64 routine. Both local
declarations have the specified form and every return is line sensitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
namespace Read

def returns (expr : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨_,false⟩::_ := ts | none
  take (expr ++ [.semi,.rc]) ts

def previous (kind : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "nextDown",.lp,.word "num",.rp,.lc] ts
  let t ← take [.word "if",.lp,.bang,.word "Number",.dot,.word "isFinite",
    .lp,.word "num",.rp,.rp,.lc,.word "return"] t
  let t ← returns [.word "num"] t
  let t ← take [.word "if",.lp,.word "num",.same,.number 0,.rp,.lc,.word "return"] t
  let t ← returns [.minus,.word "Number",.dot,.word "MIN_VALUE"] t
  let t ← take [.word kind,.word "f64",.eq,.word "new",.word "Float64Array",
    .lp,.lb,.word "num",.rb,.rp,.semi] t
  let t ← take [.word kind,.word "u64",.eq,.word "new",.word "BigUint64Array",
    .lp,.word "f64",.dot,.word "buffer",.rp,.semi] t
  let t ← take [.word "u64",.lb,.number 0,.rb,.addEq,.lp,.word "num",.word "#<",
    .number 0,.word "#?",.word "#1n",.colon,.minus,.word "#1n",.rp,.semi,.word "return"] t
  returns [.word "f64",.lb,.number 0,.rb] t

end Read
end JsProof.Test262.IntlDurationTime
