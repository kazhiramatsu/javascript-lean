import Test262IntlOptionsSyntax

/-!
The two forms install a fresh getter with distinct descriptor
attributes. The loop exhausts a dense literal of string keys. There
is no free identifier in the custom error or getter body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptions
open Values Objects


open Objects.Intl (Service)
namespace Read
open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (service ascii)

def throwing (ctor : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::ts ← take [.lp,.rp,.lc,.word "throw"] ts | none
  take [.word ctor,.lp,.rp,.semi,.rc] ts

def assertion (ctor : String) (ts : Tokens) : Option (Service × Tokens) := do
  let ⟨.arrow,false⟩::ts ← take [.word "assert",.dot,.word "throws",.lp,.word ctor,
    .comma,.lp,.rp] ts | none
  service (← take [.lc,.word "new"] ts)

def seed : Tokens → Option (Bool × Tokens)
  | ⟨.rc,_⟩::ts => some (false,ts)
  | ts => do return (true,← take [.word "type",.colon,.str (ascii "language"),.rc] ts)

def defined (ts : Tokens) : Option Program := do
  let (language,ts) ← seed (← take [.word "var",.word "options",.eq,.lc] ts)
  let ⟨.str name,_⟩::ts ← take [.semi,.word "Object",.dot,.word "defineProperty",
      .lp,.word "options",.comma] ts | none
  let ts ← throwing "Test262Error" (← take [.comma,.lc,.word "get"] ts)
  let (s,ts) ← assertion "Test262Error" (← take [.comma,.rc,.rp,.semi] ts)
  let locale::ts ← take [.lp] ts | none
  guard (locale.lexeme = .word "undefined" ∨ locale.lexeme = .str (ascii "en"))
  let [] ← take [.comma,.word "options",.rp,.semi,.rc,.rp,.semi] ts | none
  return ⟨s,locale.lexeme == .word "undefined",.defined language name⟩

def array : Tokens → Option (List Text × Tokens)
  | ⟨.rb,_⟩::ts => some ([],ts)
  | ⟨.str name,_⟩::⟨.comma,_⟩::ts => do
    let (names,ts) ← array ts
    return (name::names,ts)
  | _ => none

def computed (ts : Tokens) : Option Program := do
  let (names,ts) ← array (← take [.word "function",.word "CustomError",.lp,.rp,.lc,.rc,
    .word "const",.word "options",.eq,.lb] ts)
  let (s,ts) ← assertion "CustomError" (← take [.semi,.word "for",.lp,.word "const",
    .word "option",.word "of",.word "options",.rp,.lc] ts)
  let ts ← throwing "CustomError" (← take [.lp,.str (ascii "en"),.comma,.lc,
    .word "get",.lb,.word "option",.rb] ts)
  let [] ← take [.rc,.rp,.semi,.rc,.comma,.word "#option",.rp,.semi,.rc] ts | none
  return ⟨s,false,.computed names⟩
end Read

def parse (ts : Tokens) := Read.defined ts <|> Read.computed ts
end JsProof.Test262.IntlOptions
