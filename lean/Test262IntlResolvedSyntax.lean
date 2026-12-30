import Test262IntlConstructionSyntax

/-!
The verifier accepts only complete, fresh writable, enumerable,
configurable data descriptors. Asserted values are literal strings
or references to the corresponding inner and outer loop bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

inductive Computed where
  | string (t : Text)
  | kind
  | member
  deriving Repr, Lean.ToExpr

structure Assertion where
  key : Text
  expected : Computed
  deriving Repr, Lean.ToExpr

inductive Source where
  | explicit (kind : Text) (display : Option Text)
  | combo (name : Option String)
  deriving Repr, Lean.ToExpr

structure Case where
  fields : Source
  probes : List Assertion
  deriving Repr, Lean.ToExpr

inductive Program where
  | order (items : List Case)
  | grouped (types : List Objects.Value) (values : Option (List Objects.Value)) (test : Case)
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (ascii)

def call : List Lexeme := [.word "dn",.dot,.word "resolvedOptions",.lp,.rp]

def expression : List Lexeme := [.word "dn",.eq,.word "new",.word "Intl",.dot,
  .word "DisplayNames",.lp,.str (ascii "en-US"),.comma,.lc]

def expected (s : Source) : Tokens → Option (Computed × Tokens)
  | ⟨.str t,_⟩::ts => some (.string t,ts)
  | ⟨.word name,_⟩::ts => do
    let .combo field := s | none
    if name = "type" then return (.kind,ts)
    guard (field = some name)
    return (.member,ts)
  | _ => none

def probe (s : Source) (inlineCall : Bool) (ts : Tokens) : Option (Assertion × Tokens) := do
  let owner := if inlineCall then call else [.word "options"]
  let ⟨.str k,_⟩::t ← take ([.word "verifyProperty",.lp] ++ owner ++ [.comma]) ts | none
  let (value,t) ← expected s (← take [.comma,.lc,.word "value",.colon] t)
  let t ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,
    .word "true",.comma,.word "configurable",.colon,.word "true",.rc,.rp,.semi] t
  return (⟨k,value⟩,t)

def checked (kind : String) (fields : Source) (ts : Tokens) : Option (Case × Tokens) := do
  let t ← take ([.rc,.rp,.semi,.word kind,.word "options",.eq] ++ call ++ [.semi]) ts
  let (one,t) ← probe fields false t
  let (two,t) ← probe fields false t
  let (three,t) ← probe fields false t
  return (⟨fields,[one,two,three]⟩,t)

end Read

end JsProof.Test262.IntlResolved
