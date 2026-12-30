import Test262IntlCanonicalEffectsSyntax

/-!
The two-element cases distinguish an accessor for "1", a has trap
on "0", and a conversion that writes "1" before returning. Arguments,
receivers, computed keys and the expected output are read separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalEffects
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open IntlCanonical.Read (callee array helper trial)
open IntlConstruction.Read (ascii)

namespace Read
def first : List Lexeme := [.word "var",.word "locales",.eq,.lc,.str (ascii "0"),.colon]
def finish : List Lexeme := [.comma,.word "length",.colon,.number 2,.rc,.semi]

def accessor (a : Text) (ts : Tokens) : Option Program := do
  let t ← take (finish ++ [.word "Object",.dot,.word "defineProperty",.lp,.word "locales",.comma,
    .str (ascii "1"),.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc]) ts
  let [] ← take ([.rc,.rp,.semi] ++ statement "locales" "Test262Error") (← raises t) | none
  return .getter a

def proxy (a : Text) (ts : Tokens) : Option Program := do
  let ⟨.str b,_⟩::t ← take [.comma,.str (ascii "1"),.colon] ts | none
  let t ← take (finish ++ [.word "var",.word "p",.eq,.word "new",.word "Proxy",.lp,.word "locales",
    .comma,.lc,.word "has",.colon,.word "function",.lp,.word "_",.comma,.word "prop",.rp,.lc,
    .word "if",.lp,.word "prop",.same,.str (ascii "0"),.rp,.lc]) t
  let [] ← take ([.rc,.rc,.rp,.semi] ++ statement "p" "Test262Error") (← raises t) | none
  return .proxy a b

def change (ts : Tokens) : Option Program := do
  let ⟨.str b,_⟩::t ← take [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,
    .word "locales",.lb,.number 1,.rb,.eq] ts | none
  let ⟨.str a,false⟩::t ← take [.semi,.word "return"] t | none
  let (expected,t) ← array (← take ([.semi,.rc,.rc] ++ finish ++ IntlCanonical.Read.compare ++ callee ++
    [.lp,.word "locales",.rp,.comma]) t)
  let [] ← take [.rp,.semi] t | none
  return .change a b expected

def effects (ts : Tokens) : Option Program := do
  let t ← take first ts
  if let ⟨.str a,_⟩::tail := t then return ← accessor a tail <|> proxy a tail
  change t

def emptyCall (args : List Lexeme) := trial ++ args ++ [.rp,.comma,.lb,.rb,.rp,.semi]
def proto : List Lexeme := [.word "Number",.dot,.word "prototype"]

def boxes (ts : Tokens) : Option Program := do
  let t ← take (helper ++ emptyCall [] ++ emptyCall [.word "undefined"] ++
    emptyCall [.word "false"] ++ emptyCall [.word "true"] ++ trial ++ [.word "Symbol",.lp]) ts
  let ⟨.str desc,_⟩::t := t | none
  let ⟨.str tag,_⟩::t ← take ([.rp,.rp,.comma,.lb,.rb,.rp,.semi] ++ emptyCall [.word "NaN"] ++
    emptyCall [.number 1] ++ proto ++ [.lb,.number 0,.rb,.eq]) t | none
  let ⟨.str expected,_⟩::t ← take ([.semi] ++ proto ++ [.dot,.word "length",.eq,.number 1,.semi] ++
    trial ++ [.word "NaN",.rp,.comma,.lb]) t | none
  let [] ← take [.rb,.rp,.semi] t | none
  return .inherit desc tag expected
end Read

def parse (ts : Tokens) : Option Program := Read.reject ts <|> Read.effects ts <|> Read.boxes ts
end JsProof.Test262.IntlCanonicalEffects
