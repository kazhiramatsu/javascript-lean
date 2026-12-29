import Test262UsingCheckpointBoundary
import Test262UsingScopeRead

/-!
Read the specific break and fallthrough control-flow graphs. Every call observes its own captured cell. The optional early flag controls both the labelled break and the omission of the within-block post-declaration sample.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingCheckpoint
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll
namespace Read
open AsyncFromSync (start take booleanToken textToken)
def clock := "isRunningInSameMicrotask"
def first := "wasStartedInSameMicrotask"
def preceding := "didEvaluatePrecedingBlockStatementsInSameMicrotask"
def following := "didEvaluateFollowingBlockStatementsInSameMicrotask"
def last := "wasRunningInSameMicrotask"

def initial (k : String) (t : Tokens) :=
  take [.word "var",.word k,.eq,.word "false",.semi] t

def sample (k : String) (t : Tokens) :=
  take [.word k,.eq,.word clock,.semi] t

def declarations (early : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word clock,.eq,.word "true",.semi] t
  let t ← initial preceding (← initial first t)
  let t ← if early then some t else initial following t
  initial last t

def inner (early : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] (← start "async" t)
  let t ← sample first t
  let t ← if early then take [.word "outer",.colon,.lc] t else take [.lc] t
  let t ← sample preceding t
  let t ← if early then do
    let t ← take [.word "if",.lp,.word "BREAK_EARLY",.rp] t
    take [.word "outer",.semi] (← start "break" t)
  else some t
  let t ← start "using" (← start "await" t)
  let t ← take [.word "_",.eq,.word "null",.semi] t
  let t ← if early then some t else sample following t
  let t ← sample last (← take [.rc] t)
  take [.rc] t

def expected (name : String) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] t
  let (b,t) ← booleanToken t
  let (_,t) ← textToken (← take [.comma] t)
  return (b,← take [.rp,.semi] t)

def actual (early : Bool) (t : Tokens) : Option (List Bool) := do
  let t ← take [.word "var",.word "p",.eq,.word "f",.lp,.rp,.semi] t
  let t ← take [.word clock,.eq,.word "false",.semi,.word "await",.word "p",.semi] t
  let (f,t) ← expected first t
  let (a,t) ← expected preceding t
  let (mid,t) ← if early then pure ([],t) else do
    let (b,t) ← expected following t
    pure ([b],t)
  let (z,t) ← expected last t
  let [] ← take [.rc,.rp,.semi] t | none
  return [f,a] ++ mid ++ [z]
end Read

def parse (t : Tokens) : Option Program := do
  let t ← UsingScope.Read.asyncHead t
  let skip := AsyncFromSync.take [.word "var",.word "BREAK_EARLY",.eq,.word "true",.semi] t
  let t ← Read.declarations skip.isSome (skip.getD t)
  let t ← Read.inner skip.isSome t
  return ⟨skip.isSome,← Read.actual skip.isSome t⟩
end JsProof.Test262.UsingCheckpoint
