import Test262FunctionBodyConversionConnect

/-! Read literal parameter fragments without parsing them as formals. Only the last argument may have a method. The source spelling gate rejects escapes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme
abbrev plain := FunctionProxyMetadata.plain
abbrev lexAll := FunctionProxyMetadata.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionProxyMetadata.lexed spelling ok

def parametersAt : Nat → Tokens → Option (List Text × Tokens)
  | n+1,⟨.str s,_⟩::⟨.comma,_⟩::t => do
    let (ss,u) ← parametersAt n t
    return (s::ss,u)
  | _,t => some ([],t)

def site (ts : Tokens) : Option (Form × Tokens) := do
  let t ← tight (← take [.word "assertThrowsValue",.lp,.lp,.rp] ts)
  let t ← take [.arrow] t
  if let some t := take [.word "new"] t then return (.construct,t)
  return (.call,t)

end JsProof.Test262.FunctionBodyConversion
