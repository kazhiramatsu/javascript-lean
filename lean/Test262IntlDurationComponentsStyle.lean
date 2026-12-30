import Test262IntlDurationComponentsPush
import ObjectIntlDurationInspect

/-!
The nonnumeric helper iterates own fields in creation order. Check that the supplied style names and values account for exactly those keys and in the same order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Duration.Styles (ordered ordinary choose Form)
open PromiseMethod (take Reader)

namespace Read

def loop (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "formatDuration",.lp,.word "locale",.comma,.word "duration",
    .comma,.word "dfOpts",.rp,.lc,.word "let",.word "result",.eq,.lb,.rb,.semi] ts
  let t ← take [.word "for",.lp,.word "const",.word "unit",.word "in",.word "duration",.rp,.lc,
    .word "let",.word "nfUnit",.eq,.word "unit",.dot,.word "substring",.lp,.number 0,.comma,
    .word "unit",.dot,.word "length",.minus,.number 1,.rp,.semi] t
  let t ← take ([.word "let",.word "nf",.eq] ++ numberHead ++
    [.comma,.lc,.word "style",.colon,quote "unit",.comma,.word "unit",.colon,.word "nfUnit",
      .comma,.word "unitDisplay",.colon,.word "dfOpts",.lb,.word "unit",.rb,.rc,.rp,.semi]) t
  let t ← take [.word "result",.dot,.word "push",.lp,.word "nf",.dot,.word "format",.lp,
    .word "duration",.lb,.word "unit",.rb,.rp,.rp,.semi,.rc] t
  let t ← take [.word "for",.lp,.word "const",.word "baseStyle",.word "of",.lb,quote "long",
    .comma,quote "short",.comma,quote "narrow",.rb,.rp,.lc] t
  let t ← take ([.word "let",.word "lf",.eq] ++ listHeader ++ [.word "baseStyle",.rc,.rp,.semi,
    .word "let",.word "expected",.eq,.word "lf",.dot,.word "format",.lp,.word "result",.rp,.semi,
    .word "dfOpts",.dot,.word "style",.eq,.word "baseStyle",.semi]) t
  take ([.word "let",.word "df",.eq] ++ formatter ++ [.semi,.word "let",.word "actual",.eq,
    .word "df",.dot,.word "format",.lp,.word "duration",.rp,.semi] ++
    assertion ++ [.rp,.semi,.rc,.rc]) t

def styles : List Axis → Reader StyleMap
  | [],⟨.rc,_⟩::t => some ([],t)
  | k::ks,⟨.word name,_⟩::⟨.colon,_⟩::⟨.str v,_⟩::⟨.comma,_⟩::t => do
    guard (name = k.name)
    let form ← choose Form.name ordinary v
    let (more,t) ← styles ks t
    return ((k,form)::more,t)
  | _,_ => none

def casesOf : Nat → Tokens → Option (List StyleMap)
  | _,[] => some []
  | n+1,ts => do
    let t ← take [.word "formatDuration",.lp,.word "locale",.comma,.word "duration",.comma,.lc] ts
    let (m,t) ← styles ordered t
    let t ← take [.rp,.semi] t
    return m::(← casesOf n t)
  | _,_ => none

def varied (ts : Tokens) : Option Program := do
  let t ← loop ts
  let t ← take [.word "const",.word "duration",.eq,.lc] t
  let (xs,t) ← IntlDurationPattern.Read.fields 10 t
  guard (xs.map Prod.fst = ordered)
  let t ← take [.semi,.word "const",.word "locale",.eq,quote "es",.semi] t
  return .varied xs (← casesOf 8 t)

end Read
end JsProof.Test262.IntlDurationComponents
