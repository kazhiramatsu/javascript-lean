import Test262FunctionApplyVectorsHooks

/-! The same accessors feed both function bodies. The prototype write occurs once, between length conversion and the first application. -/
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

def slot (k : Nat) (t : Tokens) : Option (Slot × Tokens) := do
  let t ← take [.word "get",.number k,.lp,.rp,.lc,.word "steps",.dot,.word "push",.lp] t
  let (s,t) ← string t
  let (n,t) ← small (← tight (← take [.rp,.semi,.word "return"] t))
  return (⟨s,n⟩,← take [.semi,.rc,.comma] t)

def plan (t : Tokens) : Option (Plan × Tokens) := do
  let t ← take [.word "var",.word "seenThis",.comma,.word "res",.comma,.word "steps",.semi,
    .word "var",.word "argsAccessors",.eq,.lc,.word "length",.colon,.number 4,.comma] t
  let (x,t) ← slot 0 t
  let (y,t) ← slot 1 t
  let (z,t) ← slot 3 t
  let t ← take [.rc,.semi,.word "Object",.dot,.word "prototype",.lb,.number 2,.rb,.eq] t
  let (n,t) ← small t
  return (⟨x,y,z,n⟩,← take [.semi] t)

def callee (strict : Bool) := if strict then "strictArgsAsArray" else "argsAsArray"

def method (strict : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "seenThis",.eq,.str (ascii "not seen"),.semi] t
  let t ← startFunction (callee strict) strict t
  let t ← take [.word "seenThis",.eq,.word "this",.semi,.word "steps",.dot,.word "push",.lp] t
  let t ← if strict then take [.word "NaN"] t else take [.word "Math",.dot,.word "PI"] t
  let t ← tight (← take [.rp,.semi,.word "return"] t)
  let t ← take [.word "Array",.dot,.word "prototype",.dot,.word "map",.dot,.word "call",.lp,
    .word "arguments",.comma,.word "function",.lp,.word "v",.rp,.lc,.word "return"] t
  let t ← take [.word "v",.semi,.rc,.rp,.semi,.rc,.word "steps",.eq,.lb,.rb,.semi,.word "res",.eq,
    .word (callee strict),.dot,.word "apply",.lp] (← tight t)
  let t ← take [.word (if strict then "null" else "thisObj")] t
  take [.comma,.word "argsAccessors",.rp,.semi] t

def expectedValue (t : Tokens) : Option (V × Tokens) := do
  if let some t := take [.word "Math",.dot,.word "PI"] t then return (pi,t)
  if let some t := take [.number 0,.word "/",.number 0] t then return (nan,t)
  if let some t := take [.word "thisObj"] t then return (selfId,t)
  primitive t

end JsProof.Test262.FunctionApplyVectors
