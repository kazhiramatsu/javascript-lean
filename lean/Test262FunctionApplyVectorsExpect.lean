import Test262FunctionApplyVectorsMap

/-! Fixed observations of both arrays are explicit, including the final invocation whose result is discarded. -/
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

def index (name : String) (k : Nat) (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.word name,.lb,.number k,.rb,.comma] (← sameStart t)
  let (v,t) ← expectedValue t
  return (v,← message [] t)

def fields (name : String) (t : Tokens) : Option (Fields × Tokens) := do
  let t ← take [.word name,.dot,.word "length",.comma] (← sameStart t)
  let (n,t) ← small t
  let (a,t) ← index name 0 (← message [.plus,.word name] t)
  let (b,t) ← index name 1 t
  let (c,t) ← index name 2 t
  let (d,t) ← index name 3 t
  return (⟨n,a,b,c,d⟩,t)

def seenThis (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "seenThis",.comma] (← sameStart t)
  let (v,t) ← expectedValue t
  return (v,← message [] t)

def mapBody (strict : Bool) (t : Tokens) : Option (Expected × Tokens) := do
  let (v,t) ← seenThis (← method strict t)
  let (steps,t) ← fields "steps" t
  let (res,t) ← fields "res" t
  return (⟨v,steps,res⟩,t)

def lastCall (t : Tokens) : Option (V × V × Tokens) := do
  let t ← take [.word "strictArgsAsArray",.dot,.word "apply",.lp] t
  let (v,t) ← primitive t
  let (e,t) ← seenThis (← take [.comma,.word "argsAccessors",.rp,.semi] t)
  return (v,e,t)

def rows (t : Tokens) : Option Rows := do
  let (p,t) ← plan t
  let (a,t) ← mapBody false t
  let (b,t) ← mapBody true t
  let (v,e,[]) ← lastCall t | none
  return ⟨p,a,b,v,e⟩

end JsProof.Test262.FunctionApplyVectors
