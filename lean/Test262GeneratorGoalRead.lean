import Test262GeneratorGoalSyntax

/-!
All calls use the same bound constructor name. The callback
passed to assert.throws has exactly one statement. Constructor
arguments are primitive string literals, with no source evaluation
during decoding. The async line restriction applies to both kinds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := GeneratorMeta.Tokens
def lexAll := GeneratorMeta.lexAll

inductive Program where
  | pair (ctor : Family) (first second : List Text)
  | enclosing (valid direct deferred : List Text)
  | probe
  deriving Repr, Lean.ToExpr

namespace Read
open GeneratorMeta.Read (take label arguments)
open GeneratorMeta (ascii)

def expect := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
  .word "function",.lp,.rp,.lc]

def done (t : Tokens) := do take [.semi] (← label (← take [.rc] t))

def build (name : String) (t : Tokens) : Option (List Text × Tokens) := do
  let (args,t) ← arguments 3 (← take [.word name,.lp] t)
  let strings ← GeneratorMeta.Dynamic.strings args
  return (strings,← take [.semi] t)

def callback (name : String) (t : Tokens) := do
  let (xs,t) ← build name (← expect t)
  return (xs,← done t)

def pair (k : Family) (t : Tokens) : Option Program := do
  let (xs,t) ← callback k.localName t
  let (ys,[]) ← callback k.localName t | none
  return .pair k xs ys

def literal (t : Tokens) : Option Program := do
  let (id,t) ← GeneratorMeta.Read.word t
  let t ← take [.eq] t
  let (gen,t) ← if let some rest := take [.word "async"] t then do
    let ⟨.word "function",false⟩::rest := rest | none
    if let some u := take [.star] rest then some (Family.asyncGenerator,u)
    else some (Family.async,rest)
  else do
    let rest ← take [.word "function",.star] t
    some (Family.generator,rest)
  guard (id == gen.localName)
  pair gen (← take [.lp,.rp,.lc,.rc,.dot,.word "constructor",.semi] t)

def generator := "GeneratorFunction"

def enclosing (t : Tokens) : Option Program := do
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "function",
    .star,.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.semi] t
  let (valid,t) ← build generator t
  let (direct,t) ← callback generator t
  let t ← take [.word "var",.word "withinGenerator",.eq,.word "function",.star,.lp,.rp,.lc] t
  let (deferred,t) ← build generator t
  let t ← expect (← take [.rc,.semi] t)
  let t ← take [.word "withinGenerator",.lp,.rp,.dot,.word "next",.lp,.rp,.semi] t
  let [] ← done t | none
  return .enclosing valid direct deferred

def probe (t : Tokens) : Option Program := do
  let t ← take [.word "getWellKnownIntrinsicObject",.lp,
    .str (ascii "%GeneratorFunction%"),.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "isConstructor",
    .lp,.word generator,.rp,.comma,.word "true"] t
  let [] ← take [.semi,.word "new",.word generator,.lp,.rp,.semi] (← label t) | none
  return .probe

end Read

def parse (t : Tokens) : Option Program := do
  if let some u := GeneratorMeta.Read.take [.word "var"] t then
    if let some rest := GeneratorMeta.Read.take [.word Read.generator,.eq] u then
      Read.probe rest <|> Read.enclosing rest
    else Read.literal u
  else Read.pair .ordinary t
end JsProof.Test262.GeneratorGoal
