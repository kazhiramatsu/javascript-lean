import Test262IntlProbeRecordLex

/-!
The original record is used only for ownKeys and properties.
Each consumer of an ISO weekday constructs a fresh object instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
namespace Read

def instanceCall (name : String) : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,.str (ascii "en"),.rp,.dot,.word name,.lp,.rp]

def direction (ts : Tokens) : Option Program := do
  let get := instanceCall "getTextInfo"
  let (names,t) ← keys "result" false (← take (get ++ [.semi]) ts)
  let t ← attributes false (← probe "result" "direction" t)
  let t ← take ([.word "const",.word "direction",.eq] ++ get ++ [.dot,.word "direction",.semi]) t
  let [] ← finish (← take [.word "assert",.lp,.word "direction",.same,.str (ascii "rtl"),
    .word "||",.word "direction",.same,.str (ascii "ltr")] t) | none
  return .direction names

def predicate (ts : Tokens) : Option Tokens := do
  let ⟨.word "value",false⟩::t ← take [.word "function",.word "isIntegerBetweenOneAndSeven",
    .lp,.word "value",.rp,.lc,.word "return"] ts | none
  let term (n : Nat) : List Lexeme := [.word "||",.word "value",.same,.number n]
  take ([.same,.number 1] ++ [2,3,4,5,6,7].flatMap term ++ [.semi,.rc]) t

def week (ts : Tokens) : Option Program := do
  let get := instanceCall "getWeekInfo"
  let test := Runtime.Lexeme.word "isIntegerBetweenOneAndSeven"
  let (names,t) ← keys "result" false (← predicate (← take (get ++ [.semi]) ts))
  let t ← attributes false (← probe "result" "firstDay" t)
  let t ← finish (← take ([.word "assert",.lp,test,.lp] ++ get ++ [.dot,.word "firstDay",.rp]) t)
  let t ← attributes false (← probe "result" "weekend" t)
  let t ← finish (← take ([.word "assert",.lp] ++ get ++
    [.dot,.word "weekend",.dot,.word "every",.lp,test,.rp]) t)
  let t ← take ([.word "let",.word "original",.eq] ++ get ++ [.dot,.word "weekend",.semi]) t
  let [] ← take [.word "let",.word "sorted",.eq,.word "original",.dot,.word "slice",.lp,.rp,
    .dot,.word "sort",.lp,.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "original",.comma,.word "sorted",.rp,.semi] t | none
  return .week names
end Read
end JsProof.Test262.IntlProbeRecord
