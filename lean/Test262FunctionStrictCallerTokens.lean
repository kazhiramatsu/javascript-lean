import Test262FunctionStrictCallerBox

/-! Observe accesses in named function expression callbacks without ever calling the function under inspection. Explicit strict directives in the inspected declarations are mandatory. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStrictCaller
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open ThrowType (Accessors Store Invocation invoke pair proto initial functionObject standard splitLayout
  thrower callable addRestricted installed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme
abbrev plain := FunctionProxyMetadata.plain
abbrev lexAll := FunctionProxyMetadata.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionProxyMetadata.lexed spelling ok

def declaration (id : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word id,.lp,.rp,.lc,.str (ascii "use strict"),.semi] ts
  if let some t := take [.word "return"] t then
    let ⟨.number n,_⟩::t ← tight t | none
    guard (n ≤ 1000)
    return ← take [.semi,.rc] t
  take [.rc] t

def field : Tokens → Option (Field × Tokens)
  | ⟨.word "caller",_⟩::ts => some (.caller,ts)
  | ⟨.word "arguments",_⟩::ts => some (.arguments,ts)
  | _ => none

end JsProof.Test262.FunctionStrictCaller
