import Test262FunctionApplyVectorsExpect

/-! Keep the calls, catch, two coercion hooks and the final mutable instance separate. The final group exhausts all tokens. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)
open FunctionCallVectors (primitive sameStart message startFunction count catchLoop family opening)

structure Program where
  failures : Errors
  scope : Scope
  direct : Hooks
  fallback : Hooks
  maps : Rows
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (vs,a,b,c,t) ← openingLoop ts
  let (header,t) ← members t
  let (xs,thrown,caught,t) ← errors t
  let (direct,t) ← immediate t
  let (fallback,t) ← delayed t
  let maps ← rows t
  return ⟨⟨vs,a,b,c,xs,thrown,caught⟩,header,direct,fallback,maps⟩

def check (p : Program) :=
  rejects p.failures && (prefixCheck p.scope).isSome &&
    accepts p.direct && accepts p.fallback && (finish p.maps).isSome

def Verified (p : Program) :=
  FunctionCallVectors.Printable ∧ Rejections p.failures ∧ CallsPassed p.scope ∧
    Converted p.direct ∧ Converted p.fallback ∧ Finished p.maps

end JsProof.Test262.FunctionApplyVectors
