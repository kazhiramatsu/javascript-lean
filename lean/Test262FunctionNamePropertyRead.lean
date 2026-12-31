import Test262FunctionNamePropertyTable

/-! Read one object initializer and the ten corresponding property
accesses. A separate assertion observes a fresh prototype initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

structure Observation where
  property : Name
  yes : Text
  no : Text
  deriving Repr, Lean.ToExpr

structure Program where
  samples : List Sample
  queries : List Observation
  legacyName : Text
  deriving Repr, Lean.ToExpr

def observations : List Name → Tokens → Option (List Observation × Tokens)
  | [],t => some ([],t)
  | k::ks,t => do
    let t ← FunctionNameAssignment.lhs (.word "obj"::k.access) t
    let (a,b,t) ← FunctionNameFor.branch t
    let (qs,t) ← observations ks t
    return (⟨k,a,b⟩::qs,t)

def parse (ts : Tokens) : Option Program := do
  let (samples,t) ← FunctionNameFor.table (← preamble ts)
  let fn := "testPropertyDefinition"
  let t ← FunctionNameFor.routine fn t
  let t ← take [.word "var",.word "obj",.eq,.word "eval",.lp] t
  let (body,t) ← FunctionNameFor.tagged t
  let _ ← accepts body
  let (qs,t) ← observations labels (← take [.rp,.semi] t)
  let t ← take [.word "obj",.eq,.lc,.word "__proto__",.colon,.word "function",.lp,.rp,
    .lc,.rc,.rc,.semi] t
  let t ← FunctionNameAssignment.lhs [.word "obj",.dot,.word "__proto__"] t
  let (name,t) ← FunctionNameFor.string t
  let [] ← FunctionNameFor.outside fn (← take [.rp,.semi] t) | none
  return ⟨samples,qs,name⟩

end JsProof.Test262.FunctionNameProperty
