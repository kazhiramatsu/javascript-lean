import Test262FunctionParameterCutsCompile

/-! Parse both generated source builders, including the exact slice endpoint and final array element. The helper inserts newlines around the body and no newline after the formal list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme

def safe : List Char → Bool
  | [] => true
  | '\\'::'n'::t => safe t
  | '\\'::_ => false
  | _::t => safe t

def plain (s : String) := safe (bytes s)
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionParameterCuts" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def dump (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "DumpFunction",.lp,.word "...",.word "args",.rp,.lc,
    .word "let",.word "code",.eq,.str introText,.semi] ts
  let t ← take [.word "code",.addEq,.word "args",.dot,.word "slice",.lp,.number 0,
    .comma,.minus,.number 1,.rp,.dot,.word "join",.lp,.str (ascii ", "),.rp,.semi] t
  let t ← take [.word "code",.addEq,.str middle,.semi,.word "code",.addEq,
    .word "args",.lb,.word "args",.dot,.word "length",.minus,.number 1,.rb,.semi] t
  take [.word "code",.addEq,.str ending,.semi,.word "eval",.lp,.word "code",.rp,.semi,.rc] t

def loop (ts : Tokens) : Option Bool := do
  let t ← take [.semi,.word "for",.lp,.word "const",.word "test",.word "of",.word "tests",
    .rp,.lc,.word "DumpFunction",.lp,.word "...",.word "test",.rp,.semi] ts
  let ⟨.word constructorName,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp] t | none
  guard (constructorName = "SyntaxError" ∨ constructorName = "TypeError")
  let t ← tight (← take [.comma,.lp,.rp] t)
  let [] ← take [.arrow,.word "new",.word "Function",.lp,.word "...",.word "test",.rp,.rp,.semi,.rc] t | none
  return decide (constructorName = "SyntaxError")

end JsProof.Test262.FunctionParameterCuts
