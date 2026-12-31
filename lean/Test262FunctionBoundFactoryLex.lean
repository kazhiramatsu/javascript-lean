import Test262FunctionBoundFactoryCallsAll

/-! Only a real line break allows omission of the semicolon before for. The first two entries bind null. The last one omits thisArg. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

abbrev lexAll := FunctionAlias.lex

def sineCall : List Lexeme := [.word "Math",.dot,.word "sin"]
def boundCall := sineCall ++ [.dot,.word "bind",.lp,.word "null",.rp]
def proxied (what : List Lexeme) :=
  [.word "new",.word "Proxy",.lp] ++ what ++ [.comma,.lc,.rc,.rp]
def borrowed : List Lexeme := [.word "Function",.dot,.word "prototype",.dot,.word "bind",
  .dot,.word "call",.lp]

def start (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "objects",.eq,.lb] ts
  let t ← take (boundCall ++ [.comma] ++ proxied boundCall ++ [.comma]) t
  let t ← take (borrowed ++ proxied sineCall ++ [.rp,.rb]) t
  let t ← match t with
    | ⟨.semi,_⟩::t => some t
    | ⟨.word "for",true⟩::_ => some t
    | _ => none
  take [.word "for",.lp,.word "var",.word "obj",.word "of",.word "objects",.rp,.lc] t

def compareCall (s : String) : List Lexeme :=
  [.word "assert",.dot,.word "compareArray",.lp,.word "Array",.dot,.word s,.dot,
    .word "call",.lp,.word "obj"]

end JsProof.Test262.FunctionBoundFactory
