import Test262FunctionApplyVectorsBox

/-! The catch consumes the thrown primitive. Hook values, comparisons and the branches of the conditional assignment are parsed independently. -/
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

def small : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::t => if n ≤ 10000 then some (n,t) else none
  | _ => none

def string : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => if s.length ≤ 128 then some (s,t) else none
  | _ => none

def sameVariable (name : String) (t : Tokens) : Option (V × Tokens) := do
  let (v,t) ← primitive (← take [.word name,.comma] (← sameStart t))
  return (v,← message [] t)

def errors (t : Tokens) : Option (List V × V × V × Tokens) := do
  let (vs,t) ← FunctionCallVectors.loop "nonobjs" t
  let t ← catchLoop (← take [.word "fun",.dot,.word "apply",.lp,.word "thisObj",.comma,
    .word "nonobjs",.lb,.word "i",.rb] t)
  let t ← take [.word "var",.word "args",.eq,.lc,.word "get",.word "length",.lp,.rp,.lc,
    .word "throw"] t
  let (e,t) ← primitive (← tight t)
  let t ← take [.semi,.rc,.rc,.semi,.word "try",.lc,.word "fun",.dot,.word "apply",.lp,
    .word "thisObj",.comma,.word "args",.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] t
  let (v,t) ← sameVariable "e" t
  return (vs,e,v,← take [.rc] t)

def setStart (id : String) := take [.semi,.word "var",.word id,.eq,.lc,.word "length",.colon,
    .lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc]

def setEnd (id : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← small (← tight (← take [.semi,.word "return"] t))
  guard (n ≤ 32)
  return (n,← take [.semi,.rc,.rc,.rc,.semi,.word "fun",.dot,.word "apply",.lp,.lc,.rc,
    .comma,.word id,.rp,.semi] t)

def immediate (t : Tokens) : Option (Hooks × Tokens) := do
  let t ← take [.word "var",.word "called",.eq,.word "false"] t
  let t ← setStart "argsObjectLength" t
  let (v,t) ← primitive (← take [.word "called",.eq] t)
  let (n,t) ← setEnd "argsObjectLength" t
  let (e,t) ← sameVariable "called" t
  return (⟨v,none,e,n⟩,t)

def delayed (t : Tokens) : Option (Hooks × Tokens) := do
  let (s,t) ← string (← take [.word "var",.word "upvar",.eq] t)
  let t ← setStart "argsObjectPrimitiveLength" t
  let (a,t) ← string (← take [.word "upvar",.eq] t)
  let t ← tight (← take [.semi,.word "return"] t)
  let t ← take [.lc,.rc,.semi,.rc,.comma,.word "toString",.colon,.word "function",.lp,.rp,.lc,
    .word "upvar",.eq,.word "upvar",.same] t
  let (b,t) ← string t
  let (yes,t) ← string (← take [.word "?"] t)
  let (no,t) ← string (← take [.colon] t)
  let (n,t) ← setEnd "argsObjectPrimitiveLength" t
  let (e,t) ← sameVariable "upvar" t
  return (⟨.primitive (.text s),some ⟨a,b,yes,no⟩,e,n⟩,t)

end JsProof.Test262.FunctionApplyVectors
