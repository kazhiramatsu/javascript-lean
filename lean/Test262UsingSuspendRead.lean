import Test262UsingSuspendInput
import Test262UsingAbortedRead

/-!
The three Promise executors must capture the correct, distinct resolver in source order. Only one named async function is admitted. Each await, resolver call, snapshot and final expectation is checked against its own binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

namespace Read
open AsyncFromSync (take booleanToken)
open UsingAccess.Read (assertionEnd)

def gateDef (r : Pair) (t : Tokens) :=
  take [.word "var",.word r.release,.semi,.word "var",.word r.promise,.eq,.word "new",
    .word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,.lc,.word r.release,
    .eq,.word "resolve",.semi,.rc,.rp,.semi] t

def resume (r : Pair) (t : Tokens) := take [.word r.release,.lp,.rp,.semi] t
def pause (name : String) (t : Tokens) := take [.word "await",.word name,.semi] t

def capture (x : String) (t : Tokens) :=
  take [.word "var",.word x,.eq,.word "resource",.dot,.word "disposed",.semi] t

def declaration (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] (← AsyncFromSync.start "async" t)
  let awaited := AsyncFromSync.start "await" t
  let t ← AsyncFromSync.start "using" (awaited.getD t)
  let t ← take [.word "_",.eq,.word "resource",.semi] t
  let t ← pause first.promise t
  let t ← resume outer t
  let t ← pause second.promise t
  return (awaited.isSome,← take [.rc] t)

def assertion (x : String) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma] t
  let (expected,t) ← booleanToken t
  return (expected,← assertionEnd t)

def calls (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word result,.eq,.word "f",.lp,.rp,.semi] t
  let t ← capture beforeA t
  let t ← resume first t
  let t ← pause outer.promise t
  let t ← capture beforeB t
  let t ← resume second t
  let t ← pause result t
  capture afterC t
end Read

def parse (t : Tokens) : Option Program := do
  let t ← UsingScope.Read.asyncHead t
  let (k,t) ← UsingAborted.Read.resource true t
  let t ← Read.gateDef first t
  let t ← Read.gateDef outer t
  let t ← Read.gateDef second t
  let (a,t) ← Read.declaration t
  guard (a || decide (k = .sync))
  let t ← Read.calls t
  let (x,t) ← Read.assertion beforeA t
  let (y,t) ← Read.assertion beforeB t
  let (z,t) ← Read.assertion afterC t
  let [] ← AsyncFromSync.take [.rc,.rp,.semi] t | none
  return ⟨a,k,x,y,z⟩
end JsProof.Test262.UsingSuspend
