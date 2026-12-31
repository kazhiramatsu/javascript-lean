import Test262FunctionEvalWithParamReturn

/-! The source argument is lexed a second time using ordinary string literals. A template whose cooked value happens to be use strict never counts as a directive. -/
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

def close (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.semi,_⟩::t => take [.rc] t
  | _ => take [.rc] ts

def literalPlan (ts : Tokens) : Option (ObjectPlan × Tokens) := do
  let t ← take [.word "with",.lp,.lc] ts
  if let some t := take [.rc,.rp,.lc] t then return (.empty,t)
  let t ← take [.word "g"] t
  if let some t := take [.rc,.rp,.lc] t then return (.shadow,t)
  let t ← take [.comma,.lb,.word "Symbol",.dot,.word "unscopables",.rb,.colon,
    .lc,.word "g",.colon] t
  let ⟨.word v,_⟩::t := t | none
  guard (v = "true" ∨ v = "false")
  let t ← take [.rc,.rc,.rp,.lc] t
  return (.masked (decide (v = "true")),t)

def inner (ts : Tokens) : Option Body := do
  let t ← take [.word "function",.word "g",.lp,.rp,.lc] ts
  let (strict,t) := match take [.str (ascii "use strict"),.semi] t with
    | some u => (true,u)
    | none => (false,t)
  let t ← take [.word "this"] (← tight (← take [.word "return"] t))
  let (compare,t) := match take [.same,.word "undefined"] t with
    | some u => (true,u)
    | none => (false,t)
  let (p,t) ← literalPlan (← close t)
  let [] ← close (← take [.word "g",.lp,.rp] t) | none
  return ⟨strict,p,compare⟩

def compile (s : Text) : Option Body := do
  guard (s.all fun n => decide (n < 128))
  inner (← FunctionAnonymousBinding.scanBody s)

end JsProof.Test262.FunctionEvalWithParam
