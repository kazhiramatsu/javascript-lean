import Test262FunctionStrictCallerTrace

/-! Comparison with the expected class takes place after the protected operation. A wrong first expectation prevents the second call. -/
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

structure Program where
  first : Probe
  second : Probe
  deriving Lean.ToExpr

def execute (layout : Accessors) (p : Program) : Option (Bool × Store) := do
  let h ← p.first.test bar (initialState layout)
  if !p.first.typeError then return (false,h)
  let t ← p.second.test baz h
  return (p.second.typeError,t)

theorem observation {layout} (live : Active layout) (p) :
    execute layout p = some (p.first.typeError && p.second.typeError,
      if p.first.typeError then finalState layout p.first p.second
      else p.first.after layout bar (initialState layout)) := by
  have ⟨one,two⟩ := sequence live p.first p.second
  have first : p.first.test bar (initialState layout) = _ := triggered one p.first.typeError
  have second : p.second.test baz (p.first.after layout bar (initialState layout)) = _ :=
    triggered two p.second.typeError
  rw [execute,first]
  let h := p.first.after layout bar (initialState layout)
  change (if !p.first.typeError then some (false,h)
    else (p.second.test baz h).bind fun t => some (p.second.typeError,t)) = _
  rw [second]
  cases p.first.typeError <;> rfl

def check (p : Program) := (execute (standard thrower) p).any Prod.fst

end JsProof.Test262.FunctionStrictCaller
