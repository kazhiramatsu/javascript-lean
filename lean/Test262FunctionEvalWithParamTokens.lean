import Test262FunctionEvalWithParamInner

/-! Allow no-substitution templates or unescaped strings. Both the initial scan and the eval scan retain the line breaks relevant to restricted return expressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def lexAll (s : String) :=
  if FunctionProxyMetadata.plain s then FunctionEarlyEval.lex s
  else JsProof.reject "functionEvalWithParam" "escape"

structure Program where
  source : Text
  expected : V
  deriving Lean.ToExpr

def expectation : Tokens → Option (V × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "globalThis",_⟩::t => some (.object globalId,t)
  | ⟨.word "true",_⟩::t => some (flag true,t)
  | ⟨.word "false",_⟩::t => some (flag false,t)
  | _ => none

end JsProof.Test262.FunctionEvalWithParam
