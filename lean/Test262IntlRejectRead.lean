import Test262IntlRejectSyntax

/-!
Shorthand is restricted to the matching loop variable. A static
supportedLocalesOf invocation is never accepted in a new-expression,
nor a bare service as a static method. No implicit trailing statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReject
open Values Objects


open Intl.Options (Site)
namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (ascii)

def nullArg (ts : Tokens) : Option Program := do
  let (site,t) ← call (← throws "TypeError" ts)
  let (kind,t) ← match t with
    | ⟨.lb,_⟩::⟨.rb,_⟩::r => some (Locale.empty,r)
    | ⟨.str x,_⟩::r => if x = ascii "en" then some (Locale.en,r) else none
    | ⟨.word "undefined",_⟩::r => some (Locale.omitted,r)
    | _ => none
  let [] ← endAssert (← endBody (← take [.comma,.word "null"] t)) | none
  return ⟨site,kind,.nullArg⟩

def types (ts : Tokens) : Option Program := do
  let (vs,b,t) ← bound "optionsArguments" ts
  guard (b = "options")
  let (site,t) ← call (← throws "TypeError" t)
  let t ← endBody (← take [.lb,.rb,.comma,.word b] t)
  let [⟨.rc,_⟩] ← endAssert t | none
  return ⟨site,.empty,.options vs⟩

def option (b : String) (ts : Tokens) : Option (Key × Tokens) := do
  if b = "invalidOption" then
    let ⟨.str k,_⟩::t := ts | none
    return (.string k,← take [.colon,.word b,.rc] t)
  guard (b = "localeMatcher" ∨ b = "granularity")
  return (.string (ascii b),← take [.word b,.rc] ts)

def range (ts : Tokens) : Option Program := do
  let (vs,b,t) ← bound "invalidOptions" ts
  let (site,t) ← call (← throws "RangeError" t)
  let (k,t) ← option b (← take [.lb,.rb,.comma,.lc] t)
  let [] ← take [.comma,.word "#message",.word b,.rp,.semi,.rc] (← endBody t) | none
  return ⟨site,.empty,.invalid k vs⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let (announced,t) ← Read.introSite ts
  let p ← Read.nullArg t <|> Read.types t <|> Read.range t
  if let some site := announced then guard (site = p.site)
  return p

end JsProof.Test262.IntlReject
