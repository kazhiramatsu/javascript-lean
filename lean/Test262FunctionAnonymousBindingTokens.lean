import Test262FunctionAnonymousBindingInvocation

/-! Keep each unescaped argument string in the syntax tree, along with the number of post-construction calls in the expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme
abbrev plain := FunctionProxyMetadata.plain
abbrev lexAll := FunctionProxyMetadata.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionProxyMetadata.lexed spelling ok

structure Site where
  source : Text
  nested : Bool
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Site

def assertion (ts : Tokens) : Option (Site × Tokens) := do
  let ⟨.str s,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "new",.word "Function",.lp] ts | none
  let t ← take [.rp,.lp,.rp] t
  let (n,t) := match take [.lp,.rp] t with
    | some u => (true,u)
    | _ => (false,t)
  let ⟨.str exp,_⟩::t ← take [.comma] t | none
  let t ← take [.rp,.semi] t
  return (⟨s,n,exp⟩,t)

end JsProof.Test262.FunctionAnonymousBinding
