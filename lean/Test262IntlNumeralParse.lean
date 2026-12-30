import Test262IntlNumeralResolution
import ObjectIntlNumeralNested

/-!
Recognize valid but unavailable numbering names and the
independent singleton-array controls for positive seconds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumeral
open Values Objects


open Intl.Numeral
open Intl.Options (ascii)
open PromiseMethod (Reader take)

namespace Read
def givenName (t : Text) (v : Text) : Option Test := do
  let q ← input (ascii "en") (some t)
  return ⟨q,none,v⟩

def defaults (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "Intl",
    .dot,.word "RelativeTimeFormat",.comma,.str (ascii "function"),.rp,.semi] ts
  let t ← take [.word "const",.word "validNumberingSystemOptions",.eq,.lb] t
  let (items,t) ← rows text (t.length+1) t
  let t ← take [.semi,.word "for",.lp,.word "const",.word "numberingSystem",.word "of",
    .word "validNumberingSystemOptions",.rp,.lc] t
  let t ← take [.word "const",.word "rtf",.eq,.word "new",.word "Intl",.dot,
    .word "RelativeTimeFormat",.lp,.str (ascii "en"),.comma,.lc,.word "numberingSystem",
    .rc,.rp,.semi] t
  let (expected,t) ← text (← take [.word "assert",.dot,.word "sameValue",.lp,.word "rtf",
    .dot,.word "resolvedOptions",.lp,.rp,.dot,.word "numberingSystem",.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return .resolutions .relative (← items.mapM fun v => givenName v expected)

def singleton : Reader Request := fun ts => do
  let (v,t) ← text (← take [.lb] ts)
  return (← input v none,← take [.rb] t)

def included (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "localesAndResults",.eq,.lb] ts
  let (xs,t) ← rows singleton (t.length+1) t
  let ⟨.number n,_⟩::t ← take [.semi,.word "const",.word "seconds",.eq] t | none
  let t ← take [.semi,.word "for",.lp,.word "const",.word "locale",.word "of",
    .word "localesAndResults",.rp,.lc] t
  let t ← take [.word "const",.word "formatted",.eq,.word "new",.word "Intl",.dot,
    .word "RelativeTimeFormat",.lp,.word "locale",.comma,.lc,.word "style",.colon,
    .str (ascii "short"),.rc,.rp,.dot,.word "format",.lp,.word "seconds",.comma,
    .str (ascii "seconds"),.rp,.semi] t
  let t ← take [.word "const",.word "expected",.eq,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp,.word "locale",.rp,.dot,.word "format",.lp,.word "seconds",.rp,.semi] t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "formatted",.dot,
    .word "includes",.lp,.word "expected",.rp,.comma,.word "true",.comma,
    template "locale: ${locale}",.rp,.semi,.rc] t | none
  return .included xs n
end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => Read.matrix ts
  | ⟨.word "const",_⟩::_ => Read.included ts
  | _ => Read.defaults ts

end JsProof.Test262.IntlNumeral
