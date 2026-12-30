import Test262AnnexDateExecution
import Test262DateMutationCheck

/-! The method definition captures dt and valueOfCalled. Reuse the
Date mutation reader's complete callback, including restricted line
terminators for increment and return. Only the outer method is legacy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateHook
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)
open DateMutation (Setup Replacement Started Replaced)
open DateHook (Clean Hook)
open TemporalLex (Tokens take endTest)
open DateExpr.Parser (signed)

abbrev lexAll := TemporalLex.lexAll

inductive Claim where
  | legacy (expected : Epoch)
  | standard (claim : DateMutation.Claim)
  deriving Lean.ToExpr

structure Program where
  start : Dates.Input
  setup : Option Setup
  input : Replacement
  answer : Int
  count : Nat
  claims : List Claim
  deriving Lean.ToExpr

def claim (ts : Tokens) : Option (Claim × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,
      .word "dt",.dot,.word "getYear",.lp,.rp,.comma] ts then
    let (.numeric v,t) ← DateGetter.Parser.expected false t | none
    return (.legacy v,← endTest t)
  let (c,t) ← DateMutation.Parser.claim ts
  return (.standard c,t)

def claims : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← claim t
    return x::(← claims n t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "dt",.eq,.word "new",.word "Date",.lp] ts
  let (start,t) ← if let some t := take [.word "NaN"] t then
      pure (Dates.Input.invalid,t)
    else do
      let (n,t) ← signed t
      pure (Dates.Input.millis n,t)
  let (setup,t) ← DateMutation.Parser.setup (← take [.rp,.semi] t)
  let ((input,answer),t) ← DateMutation.Parser.closure t
  let ⟨.js (.number count),_⟩::t ← take [.word "var",.word "result",.eq,
    .word "dt",.dot,.word "setYear",.lp,.word "value",.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "valueOfCalled",.comma] t | none
  let xs ← claims 16 (← endTest t)
  guard (!xs.isEmpty)
  return ⟨start,setup,input,answer,count,xs⟩

end JsProof.Test262.AnnexDateHook
