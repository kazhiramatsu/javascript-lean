import Test262FunctionNameBindingTokens

/-! The first two loops also execute var bindings. No such binding is present in the plain-parameter loop. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

structure Block where
  parameter : Text
  expectation : Assertion
  declaration : Option Text
  deriving Repr, Lean.ToExpr

def region (k : Site) (ts : Tokens) : Option (Block × Tokens) := do
  let t ← FunctionNameFor.routine k.routine ts
  let (q,t) ← FunctionNameFor.direct (← take [.word "var",.word "f",.eq] t)
  let t ← take ([.word "assert",.dot,.word "sameValue",.lp,.word "f",.lp] ++ k.empty ++
    [.rp,.dot,.word "name",.comma]) t
  let (yes,no,t) ← FunctionNameFor.branch t
  if k == .parameter then
    return (⟨q,⟨yes,no⟩,none⟩,← FunctionNameFor.outside k.routine t)
  let (v,t) ← FunctionNameFor.direct t
  return (⟨q,⟨yes,no⟩,some v⟩,← FunctionNameFor.outside k.routine t)

structure Program where
  samples : List Sample
  fields : Block
  items : Block
  params : Block
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← FunctionNameFor.table ts
  let (a,t) ← region .field t
  let (b,t) ← region .element t
  let (c,[]) ← region .parameter t | none
  return ⟨xs,a,b,c⟩

end JsProof.Test262.FunctionNameBinding
