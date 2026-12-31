import Test262FunctionEvalDeclarationOrdered

/-! Concatenate literal body fragments using UTF-16 code units, with no added delimiters. Backslash escapes and non-primitive expected values are excluded. -/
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

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme
abbrev plain := FunctionProxyMetadata.plain
abbrev lexAll := FunctionProxyMetadata.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionProxyMetadata.lexed spelling ok

def fragments : Nat → Tokens → Option (Text × Tokens)
  | 0,_ => none
  | n+1,⟨.str s,_⟩::⟨.plus,_⟩::t => do
    let (u,t) ← fragments n t
    return (s ++ u,t)
  | _+1,⟨.str s,_⟩::t => some (s,t)
  | _,_ => none

def assertion (ts : Tokens) : Option (Site × Tokens) := do
  let (s,t) ← fragments 6 (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "new",.word "Function",.lp] ts)
  let t ← take [.rp,.lp,.rp] t
  let (call,t) := match take [.lp,.rp] t with
    | some t => (true,t)
    | _ => (false,t)
  let (v,t) ← ParameterScope.Read.literal (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let x := Site.mk s call v
  guard (valid x)
  return (x,t)

end JsProof.Test262.FunctionEvalDeclaration
