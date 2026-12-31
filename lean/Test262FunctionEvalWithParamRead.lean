import Test262FunctionEvalWithParamTokens

/-! The outer function is sloppy. No names in the parameter expression can capture intrinsic eval or the inner function's fresh binding. -/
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

def parse (ts : Tokens) : Option Program := do
  let ⟨.str s,_⟩::t ← take [.word "function",.word "f",.lp,.word "a",.eq,
    .word "eval",.lp] ts | none
  guard (compile s).isSome
  let t ← take [.rp,.rp,.lc,.word "return"] t
  let t ← close (← take [.word "a"] (← tight t))
  let t := match t with | ⟨.semi,_⟩::u => u | _ => t
  let (v,t) ← expectation (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "f",.lp,.rp,.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨s,v⟩

def check (p : Program) :=
  match compile p.source with
  | none => false
  | some b => decide (evaluate b = some p.expected)

end JsProof.Test262.FunctionEvalWithParam
