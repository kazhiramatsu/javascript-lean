import Test262IntlLocaleInfoSyntax

/-!
The counted loops use postfix increment on one line. A typed
diagnostic message may concatenate the current primitive tag.
Read array predicates independently of the sorted and exclusion loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleInfo
open Values Objects


open Intl.Info (Tag)
open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def counted (idx collection : String) (ts : Tokens) : Option Tokens := do
  let ⟨.increment,false⟩::t ← take [.word "for",.lp,.word "var",.word idx,.eq,.number 0,.semi,.word idx,
    .word "<",.word collection,.dot,.word "length",.semi,.word idx] ts | none
  take [.rp,.lc] t

def diagnostic (ts : Tokens) : Option Tokens := do
  let ⟨.comma,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::⟨.word "tag",_⟩::⟨.plus,_⟩::⟨.str _,_⟩::t := ts | none
  take [.rp,.semi] t

def exclusion (s : String) (ts : Tokens) : Option Tokens := do
  diagnostic (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "collations",.lb,.word "j",.rb,.comma,.str (ascii s)] ts)

def loop (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "tags",.eq,.lb] ts
  let (raw,t) ← choices t.length t
  let tags ← raw.mapM tag
  let t ← counted "i" "tags" (← take [.semi] t)
  let t ← take [.word "var",.word "tag",.eq,.word "tags",.lb,.word "i",.rb,.semi] t
  let get := base (.word "tag") "getCollations"
  if let some u := take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] t then
    let [] ← take [.rc] (← diagnostic (← take (get ++ [.rp]) u)) | none
    return .collations .array tags
  let t ← take ([.word "var",.word "collations",.eq] ++ get ++ [.semi]) t
  if let some u := take [.word "var",.word "sortedCollations",.eq] t then
    let tail ← take ([.lb,.rb,.dot,.word "concat",.lp] ++ get ++ [.rp,.dot,.word "sort",
      .lp,.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,.word "collations",
      .comma,.word "sortedCollations"]) u
    let [] ← take [.rc] (← diagnostic tail) | none
    return .collations .sorted tags
  let t ← diagnostic (← take [.word "assert",.dot,.word "notSameValue",.lp,.word "collations",
    .dot,.word "length",.comma,.number 0] t)
  let t ← counted "j" "collations" t
  let [] ← take [.rc,.rc] (← exclusion "search" (← exclusion "standard" t)) | none
  return .collations .permitted tags

def cycles (t : Tokens) : Option Program := do
  let (x,t) ← call "getHourCycles" t
  let t ← positive (← take [.semi,.word "assert",.lp,.word "output"] t)
  let ⟨.arrow,false⟩::t ← take [.word "output",.dot,.word "forEach",.lp,.word "hc"] t | none
  let u ← take [.lc,.word "if",.lp,.bang,.lb] t
  let (xs,t) ← choices u.length u
  let ⟨.word "new",false⟩::t ← take [.dot,.word "includes",.lp,.word "hc",.rp,.rp,.word "throw"] t | none
  let [] ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rp,.semi] t | none
  return .cycleList x xs
end Read

end JsProof.Test262.IntlLocaleInfo
