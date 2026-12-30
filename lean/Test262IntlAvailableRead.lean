import Test262IntlAvailableSyntax

/-!
Bind the order of both matcher names, both indexOf calls and
the eager join in the final assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlAvailable
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (ascii assertion)
open IntlSupportedDefault.Read (locale)
open IntlSupportedLists.Read (helper each matcher close invoke size format)
open PromiseMethod (take message)

namespace Read
def notSame : List Lexeme := [.word "assert",.dot,.word "notSameValue",.lp]

def search (name item : String) : List Lexeme :=
  [.word name,.dot,.word "indexOf",.lp,.word item,.rp,.comma,.minus,.number 1]

def single (ts : Tokens) : Option Program := do
  let t ← take (locale ++ invoke "supportedLocales" [.lb,.word "defaultLocale",.rb] ++
    notSame ++ search "supportedLocales" "defaultLocale") ts
  let [] ← take close (← message t) | none
  return .single

def both (ts : Tokens) : Option Program := do
  let t ← take ([.lb,.str (ascii "lookup"),.comma,.str (ascii "best fit"),.rb] ++
    each "matcher" ++ locale ++ [.word "var",.word "noLinguisticContent",.eq,.str (ascii "zxx"),
      .semi] ++ invoke "supported" ([.lb,.word "defaultLocale",.comma,.word "noLinguisticContent",
      .rb,.comma] ++ matcher) ++ notSame ++ search "supported" "defaultLocale") ts
  let t ← take (assertion ++ search "supported" "noLinguisticContent") (← format t "matcher")
  let ⟨.str _,_⟩::⟨.plus,_⟩::t ← take (assertion ++ size "supported" ++
    [.word "#gt",.number 1,.comma,.word "false",.comma]) (← format t "matcher") | none
  let t ← take [.word "supported",.dot,.word "join",.lp,.str (ascii ", "),.rp,.plus] t
  let ⟨.str _,_⟩::⟨.plus,_⟩::⟨.word "matcher",_⟩::⟨.plus,_⟩::⟨.str _,_⟩::t := t | none
  let [] ← take ([.rp,.semi] ++ close ++ close) t | none
  return .both
end Read

def parse (ts : Tokens) : Option Program := do
  if let some rest := take helper ts then
    if let ⟨.lb,_⟩::_ := rest then return ← Read.both rest
    return ← Read.single rest
  Read.direct ts
end JsProof.Test262.IntlAvailable
