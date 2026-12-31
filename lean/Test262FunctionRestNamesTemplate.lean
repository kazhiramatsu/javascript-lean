import Test262FunctionRestNamesTokens

/-! Read the strict, no-parameter helper. The unused var initializer has no influence on iteration. The loop's own array determines the sequence of direct eval calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def attempt (marker : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] ts
  take [.arrow,.word "eval",.lp,.word marker,.rp,.rp,.semi] (← tight t)

def helper (ts : Tokens) : Option (List Name) := do
  let t ← take [.word "function",.word "h",.lp,.rp,.lc,.str (ascii "use strict"),.semi,
    .word "var",.word "badNames",.eq,.lb] ts
  let (_,t) ← names 6 t
  let t ← take [.semi,.word "for",.lp,.word "var",.word "badName",.word "of",.lb] t
  let (ns,t) ← names 6 t
  let t ← attempt "#arrowTemplate" (← take [.rp,.lc] t)
  let t ← attempt "#declTemplate" t
  let [] ← take [.rc,.rc,.word "h",.lp,.rp,.semi] t | none
  return ns

end JsProof.Test262.FunctionRestNames
