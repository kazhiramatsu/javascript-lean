import Test262IntlSupportedDefaultSyntax

/-!
The grammar keeps the constructor identical at every site. An optional
extra call checks the zero-argument result with Array.isArray.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlAvailable
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (service assertion ascii)
open PromiseMethod (take message)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSupportedDefault.lexAll

inductive Program where
  | direct (owner : Intl.Service) (typeTest arrayTest : Bool)
  | single
  | both
  deriving Repr, Lean.ToExpr

namespace Read

def owner (s : Intl.Service) : List Lexeme := [.word "Intl",.dot,.word s.name]
def method (s : Intl.Service) : List Lexeme := owner s ++ [.dot,.word "supportedLocalesOf"]

def bindings (kw : String) : List Lexeme :=
  [.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",.semi,
   .word kw,.word "notSupported",.eq,.str (ascii "zxx"),.semi,
   .word kw,.word "requestedLocales",.eq,.lb,.word "defaultLocale",.comma,.word "notSupported",
   .rb,.semi,.word kw,.word "supportedLocales"]

def direct (ts : Tokens) : Option Program := do
  let modern : Bool := match ts with
    | ⟨.word "assert",_⟩::_ => true
    | _ => false
  let kw := if modern then "const" else "var"
  let (s,t) ← if modern then do
      let (s,t) ← service (← take (assertion ++ [.word "typeof"]) ts)
      let t ← message (← take [.dot,.word "supportedLocalesOf",.comma,.str (ascii "function")] t)
      pure (s,← take ([.word kw,.word "defaultLocale",.eq,.word "new"] ++ owner s) t)
    else service (← take [.word kw,.word "defaultLocale",.eq,.word "new"] ts)
  let t ← take ([.lp,.rp] ++ bindings kw) t
  let t ← if modern then pure t else
    message (← take ([.semi,.word "assert",.lp] ++ owner s ++
      [.dot,.word "hasOwnProperty",.lp,.str (ascii "supportedLocalesOf"),.rp]) t)
  let call : List Lexeme := if modern then [] else [.word "supportedLocales"]
  let t ← take (call ++ [.eq] ++ method s ++ [.lp,.word "requestedLocales",.rp,.semi] ++
    assertion ++ [.word "supportedLocales",.dot,.word "length",.comma,.number 1]) t
  let t ← message (← take (assertion ++ [.word "supportedLocales",.lb,.number 0,.rb,
    .comma,.word "defaultLocale"]) (← message t))
  if t.isEmpty then return .direct s modern false
  let [] ← take ([.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] ++ method s ++
    [.lp,.rp,.rp,.rp,.semi]) t | none
  return .direct s modern true

end Read
end JsProof.Test262.IntlAvailable
