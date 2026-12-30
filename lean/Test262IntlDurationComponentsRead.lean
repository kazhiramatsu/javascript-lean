import Test262IntlDurationComponentsStyle

/-!
The last program compares a decimal literal formatted by NumberFormat with a real component record rounded by DurationFormat. Both use truncation. Require all source tokens including the literal assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

namespace Read

def casesHalf : Nat → Reader (List Half)
  | _,⟨.rb,_⟩::t => some ([],t)
  | fuel+1,ts => do
    let ⟨.number width,_⟩::t ← take [.lc,.word "fractionalDigits",.colon] ts | none
    guard (width ≤ 9)
    let ⟨.str d,_⟩::t ← take [.comma,.word "numericValue",.colon,.word "#fraction"] t | none
    let t ← take [.comma,.word "duration",.colon,.lc] t
    let (xs,t) ← IntlDurationPattern.Read.fields 10 t
    let t := (take [.comma] t).getD t
    let t ← take [.rc] t
    let t ← match t with
      | ⟨.comma,_⟩::u => some u
      | ⟨.rb,_⟩::_ => some t
      | _ => none
    let (more,t) ← casesHalf fuel t
    return (⟨width,d,xs⟩::more,t)
  | _,_ => none

def halves (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "durations",.eq,.lb] ts
  let (xs,t) ← casesHalf 10 t
  let t ← take [.semi,.word "for",.lp,.word "const",.lc,.word "numericValue",.comma,
    .word "fractionalDigits",.comma,.word "duration",.rc,.word "of",.word "durations",.rp,.lc] t
  let t ← take [.word "const",.word "df",.eq,.word "new",.word "Intl",.dot,.word "DurationFormat",
    .lp,quote "en",.comma,.lc,.word "seconds",.colon,quote "numeric",.comma,
    .word "fractionalDigits",.rc,.rp,.semi] t
  let t ← take [.word "const",.word "nf",.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",
    .lp,quote "en",.comma,.lc,.word "maximumFractionDigits",.colon,.word "fractionalDigits",
    .comma,.word "roundingMode",.colon,quote "trunc",.rc,.rp,.semi] t
  let t ← take [.word "const",.word "expected",.eq,.word "nf",.dot,.word "format",
    .lp,.word "numericValue",.rp,.semi] t
  let msg := "Intl.DurationFormat should format seconds, milliseconds and microseconds with " ++
    "`roundingMode: \"trunc\"`"
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "df",.dot,.word "format",
    .lp,.word "duration",.rp,.comma,.word "expected",.comma,quote msg,.rp,.semi,.rc] t | none
  return .truncate xs

end Read

def parse (ts : Tokens) :=
  Read.halves ts <|> Read.combined ts <|> Read.subsecond ts <|> Read.varied ts

end JsProof.Test262.IntlDurationComponents
