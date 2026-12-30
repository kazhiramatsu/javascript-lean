import Test262SmStrictPutLoop

/-!
The two property accesses in each pair are distinct Script assertions. The raw use-strict spellings, property references, receiver checks, return values, ASI and Proxy handler contents are all parsed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (Elements realm expr same)
open Assign (indexKey)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Pair where
  dotted : Text
  indexed : Text
  deriving Repr,Lean.ToExpr

structure Body where
  first : Text
  before : Pair
  expectedKey : Text
  trapValue : Text
  intercepted : Pair
  retained : Pair
  second : Text
  forwarded : Pair
  after : Pair
  deriving Repr,Lean.ToExpr

structure Program where
  items : Elements
  code : Body
  deriving Repr,Lean.ToExpr

def side (a b : String) (ts : Tokens) : Option Tokens := do
  finish (← take [.word a,.comma,.word b,.rp] (← same ts))

def textEnd (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.comma] t)
  pure (s,← finish (← take [.rp] t))

def checks (keyName : String) (t : Tokens) : Option (Pair × Tokens) := do
  let (a,t) ← textEnd (← take [.word "value",.dot,.word keyName] (← same t))
  let (b,t) ← textEnd (← take [.word "value",.lb,.word keyName,.rb] (← same t))
  pure (⟨a,b⟩,t)

def result (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← tight (← take [.word "return"] t))
  pure (s,← take [.rc] (← finish t))

def getter (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.lp,.rp,.lc,SmGeneratorSyntax.directive,.semi] t
  result (← side "this" "value" t)

def setProto := take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "prototype",.comma,
  .word "proxy",.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← SmStrictPut.elements ts
  let t ← SmStrictPut.name "getter2" (← SmStrictPut.name "getter" t)
  let t ← SmStrictPut.loop (← SmStrictPut.name "key" t)
  let t ← take [.word "let",.word "prototype",.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "value",.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word "prototype",.comma,.str (ascii "getter"),.comma,.lc,.word "get",.colon,.word "function"] t
  let (first,t) ← getter t
  let (before,t) ← checks "getter" (← finish (← take [.rc,.rp] t))
  let t ← take [.word "let",.word "proxy",.eq,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,
    .word "get",.lp,.word "target",.comma,.word "property",.comma,.word "receiver",.rp,.lc] t
  let (k,t) ← textEnd (← take [.word "property"] (← same t))
  let (v,t) ← result (← side "receiver" "value" t)
  let t ← setProto (← take [.rc,.rp,.semi] t)
  let (a,t) ← checks "key" t
  let (b,t) ← checks "getter" t
  let t ← take [.word "proxy",.eq,.word "new",.word "Proxy",.lp,.lc,.word "get",.word "getter2"] t
  let (second,t) ← getter t
  let t ← setProto (← take [.rc,.comma,.lc,.rc,.rp,.semi] t)
  let (c,t) ← checks "getter2" t
  let (d,t) ← checks "getter" t
  let [] ← take [.rc] t | none
  pure ⟨xs,first,before,k,v,a,b,second,c,d⟩

end JsProof.Test262.SmStrictGet
