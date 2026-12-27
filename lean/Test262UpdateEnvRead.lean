import Test262Update
import Test262CompoundEnv

/-!
The surrounding Script is non-strict. A nested strict closure may still
capture a with environment. Escaped directives do not activate strict mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)

abbrev Tokens := Update.Tokens

def lexAll (s : String) : Result Tokens :=
  if (bytes s).any (· == '\\') then reject "syntax" "escaped token or directive"
  else Update.lexAll s

structure Mutation where
  old : V
  op : Operation
  deriving Repr, Lean.ToExpr

structure Recreate where
  outer : Outer
  original : V
  update : Mutation
  expectedInner : V
  expectedOuter : V
  deriving Repr, Lean.ToExpr

structure Deleted where
  withScope : Bool
  count : Nat
  update : Mutation
  expected : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | recreate (trial : Recreate)
  | deleted (trial : Deleted)
  | never (op : Operation)
  | builtin (op : Operation)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open CompoundEnv.Read (numeric getter assertion path enter outerX defineGlobal increment)

def operation (x : String) (t : Tokens) : Option (Operation × Tokens) := do
  if let some (dir,t) := Update.Read.direction t then
    return (⟨dir,.before⟩,← take [.word x,.semi] t)
  let t ← take [.word x] t
  sameLine t
  let (dir,t) ← Update.Read.direction t
  return (⟨dir,.after⟩,← take [.semi] t)

def update (old : V) (t : Tokens) : Option (Mutation × Tokens) := do
  let (op,t) ← operation "x" t
  return (⟨old,op⟩,t)

def single (placement : Outer) (ts : Tokens) : Option (Recreate × Tokens) := do
  let (original,t) ← outerX ts
  let (old,t) ← getter "scope" t
  let (assign,t) ← update old (← enter "scope" t)
  let (inner,t) ← assertion (path "scope") (← take [.rc] t)
  let (outer,t) ← assertion [.word "x"] t
  return (⟨placement,original,assign,inner,outer⟩,t)

def nested (ts : Tokens) : Option Recreate := do
  let (original,t) ← numeric (← take [.word "var",.word "outerScope",.eq,.lc,.word "x",.colon] ts)
  let (old,t) ← getter "innerScope" (← take [.rc,.semi] t)
  let (assign,t) ← update old (← enter "innerScope" (← enter "outerScope" t))
  let (inner,t) ← assertion (path "innerScope") (← take [.rc,.rc] t)
  let (outer,[]) ← assertion (path "outerScope") t | none
  return ⟨.nested,original,assign,inner,outer⟩


def strictCall (old : V) (ts : Tokens) : Option (Mutation × Tokens) := do
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.str (GeneratorMeta.ascii "use strict"),
    .semi,.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] ts
  sameLine t
  let (op,t) ← update old (← CompoundEnv.Read.increment (← take [.arrow,.lc] t))
  let t ← CompoundEnv.Read.increment (← take [.rc,.rp,.semi] (← CompoundEnv.Read.increment t))
  return (op,← take [.rc,.rp,.lp,.rp,.semi] t)

def deleted (ts : Tokens) : Option Deleted := do
  let ⟨.number n,_⟩::t ← take [.word "var",.word "count",.eq] ts | none
  let t ← take [.semi] t
  let (w,op,t) ← if let some (old,rest) := getter "scope" t then do
    let (op,t) ← strictCall old (← enter "scope" rest)
    pure (true,op,← take [.rc] t)
  else do
    let (old,t) ← defineGlobal t
    let (op,t) ← strictCall old t
    pure (false,op,t)
  let (v,t) ← numeric (← take [.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] t)
  let obj := if w then "scope" else "this"
  let [] ← take [.rp,.semi,.word "assert",.lp,.bang,.lp,.str (GeneratorMeta.ascii "x"),
    .word "in",.word obj,.rp,.rp,.semi] t | none
  return ⟨w,n,op,v⟩


end Read

def parse (ts : Tokens) : Option Program := do
  if let some (op,[]) := Read.operation "eval" ts then return .builtin op
  if let some t := ProtoRealm.Read.take [.word "if",.lp,.word "false",.rp,.lc] ts then
    let (op,t) ← Read.operation "arguments" t
    let [] ← ProtoRealm.Read.take [.rc] t | none
    return .never op
  if let some t := ProtoRealm.Read.take [.word "function",.word "testFunction",.lp,.rp,.lc] ts then
    let (test,t) ← Read.single .local t
    let [] ← ProtoRealm.Read.take [.rc,.word "testFunction",.lp,.rp,.semi] t | none
    return .recreate test
  if let some (test,[]) := Read.single .global ts then return .recreate test
  if let some test := Read.nested ts then return .recreate test
  return .deleted (← Read.deleted ts)
end JsProof.Test262.UpdateEnv
