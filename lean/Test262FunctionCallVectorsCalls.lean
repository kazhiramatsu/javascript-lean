import Test262FunctionCallVectorsRead

/-! Assignment targets are lexical names. The only shareable object is introduced between the two regions of the sloppy variable-arity test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

inductive Action where
  | receiver (v : V)
  | constructorVar (k : Family)
  | list (vs : List V)
  | invoke (vs : List V)
  deriving Repr, Lean.ToExpr

def action (name : String) (bound : Bool) (t : Tokens) : Option (Action × Tokens) := do
  if let some t := take [.word "seenThis",.eq] t then
    let (v,t) ← input bound t
    return (.receiver v,← take [.semi] t)
  if let some t := take [.word "seenThisBox",.eq] t then
    let (k,t) ← family t
    return (.constructorVar k,← take [.semi] t)
  if let some t := take [.word "args",.eq,.lb] t then
    let (vs,t) ← args (input bound) .rb t
    return (.list vs,← take [.semi] t)
  let t ← take [.word name,.dot,.word "call",.lp] t
  let (vs,t) ← args (input bound) .rp t
  return (.invoke vs,← take [.semi] t)

def block (name : String) (bound : Bool) :
    Nat → Tokens → Option (List Action × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some (a,t) := action name bound t then
      let (as,t) ← block name bound n t
      return (a::as,t)
    return ([],t)

def calls (name : String) (bound : Bool) (t : Tokens) := do
  let (as,t) ← block name bound 65 t
  guard (as.any fun a => match a with | .invoke _ => true | _ => false)
  return (as,t)

structure Program where
  arity : Nat
  failures : List V
  sloppyCount : Nat
  first : List Action
  strictCount : Nat
  second : List Action
  third : List Action
  fourth : List Action
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ⟨.number arity,_⟩::t ← take [.word "Function",.dot,.word "prototype",.dot,.word "call",.dot,
    .word "length",.comma] (← sameStart (← opening ts)) | none
  guard (arity ≤ 128)
  let (bad,t) ← badCall (← take [.rp,.semi] t)
  let (n,t) ← count (← identity "global" (← startFunction "none" false t))
  let (a,t) ← calls "none" false (← take [.rc] t)
  let t ← take [.word "var",.word "seenThis",.semi] t
  let (m,t) ← count (← identity "seenThis" (← startFunction "strictNone" true t))
  let (b,t) ← calls "strictNone" false (← take [.rc] t)
  let t ← take [.word "var",.word "seenThisBox",.comma,.word "args",.semi] t
  let t ← compareBody false (← startFunction "some" false t)
  let (c,t) ← calls "some" false t
  let t ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi] t
  let (d,t) ← calls "some" true t
  let t ← compareBody true (← startFunction "strictSome" true t)
  let (e,[]) ← calls "strictSome" true t | none
  return ⟨arity,bad,n,a,m,b,c++d,e⟩

end JsProof.Test262.FunctionCallVectors
