import Test262FunctionEvalDeclarationTokens

/-! All assertions must be consumed. Neither parser accepts arbitrary code generation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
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
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

def assertions : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← assertion t
    return x::(← assertions n t)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  assertions 4 ts

end JsProof.Test262.FunctionEvalDeclaration
