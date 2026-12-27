import ObjectAssignmentEnv
import Test262CompoundEnv
import ObjectAssignmentProperty
import Test262CompoundAccess

/-!
Read both operands of the comma expression and both comparisons.
A direct eval is restricted to an ASCII var x declaration without
directives or unrelated bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open CompoundEnv (Outer property unsupported load context)

abbrev Tokens := Compound.Tokens
abbrev lexAll := CompoundEnv.lexAll

inductive Change where
  | remove (old : V)
  | create (inserted : V)
  | declare (source : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  outer : Outer
  start : V
  effect : Change
  result : V
  inside : V
  outside : V
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open CompoundEnv.Read (path enter numeric outerX)
open JsProof.Test262.Runtime (Lexeme)

def inner (source : Text) : Option (Option V) := do
  guard (source.all (fun c => c ≤ 127))
  let .ok t := Compound.lexAll (String.ofList (source.map Char.ofNat)) | none
  if let some [] := take [.word "var",.word "x",.semi] t then return none
  let (v,[]) ← outerX t | none
  return some v

def assertion (atKey : List Lexeme) (ts : Tokens) : Option (V × Tokens) := do
  let t ← take atKey (← take [.word "if",.lp] ts)
  let t ← take [.word "!=="] t
  let (expected,t) ← if let some t := take [.word "undefined"] t then
    pure (Value.undef,t) else numeric t
  let t ← take [.rp,.lc,.word "throw"] t
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← take atKey (← take [.plus,.lp] t)
  return (expected,← take [.rp,.rp,.semi,.rc] t)

def recordX (s : String) (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← numeric (← take [.word "var",.word s,.eq,.lc,.word "x",.colon] ts)
  return (v,← take [.rc,.semi] t)

def remove (where_ : Outer) (start : V) (ts : Tokens) : Option (Program × Tokens) := do
  let nested := match where_ with | .nested => true | _ => false
  let obj := if nested then "innerScope" else "scope"
  let (old,t) ← recordX obj ts
  let t ← if nested then enter "outerScope" t else pure t
  let t ← take [.word "x",.eq,.lp,.word "delete",.word obj,.dot,.word "x",.comma] (← enter obj t)
  let (rhs,t) ← numeric t
  let t ← take [.rp,.semi,.rc] t
  let t ← if nested then take [.rc] t else pure t
  let (inside,t) ← assertion (path obj) t
  let (outside,t) ← assertion (if nested then path "outerScope" else [.word "x"]) t
  return (⟨where_,start,.remove old,rhs,inside,outside⟩,t)

def other (ts : Tokens) : Option Program := do
  let (start,t) ← outerX ts
  let (effect,result,inside,t) ← if let some t := take [.word "var",.word "innerX",.eq,
      .lp,.word "function",.lp,.rp,.lc,.word "x",.eq,.lp,.word "eval",.lp] t then do
    let (.string source,t) ← stringKey t | none
    let _ ← inner source
    let (value,t) ← numeric (← take [.rp,.comma] t)
    let t ← take [.rp,.semi,.word "return"] t
    sameLine t
    let (seen,t) ← assertion [.word "innerX"]
      (← take [.word "x",.semi,.rc,.rp,.lp,.rp,.semi] t)
    pure (Change.declare source,value,seen,t)
  else do
    let t ← enter "scope" (← take [.word "var",.word "scope",.eq,.lc,.rc,.semi] t)
    let (v,t) ← numeric (← take [.word "x",.eq,.lp,.word "scope",.dot,.word "x",.eq] t)
    let (value,t) ← numeric (← take [.comma] t)
    let (seen,t) ← assertion (path "scope") (← take [.rp,.semi,.rc] t)
    pure (Change.create v,value,seen,t)
  let (outside,t) ← assertion [.word "x"] t
  let [] ← take [.rc,.word "testAssignment",.lp,.rp,.semi] t | none
  return ⟨.local,start,effect,result,inside,outside⟩
end Read

def parse (t : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "function",.word "testAssignment",.lp,.rp,.lc] t then
    return ← Read.other t
  if let some t := ProtoRealm.Read.take [.word "function",.word "testFunction",.lp,.rp,.lc] t then
    let (v,t) ← CompoundEnv.Read.outerX t
    let (p,t) ← Read.remove .local v t
    let [] ← ProtoRealm.Read.take [.rc,.word "testFunction",.lp,.rp,.semi] t | none
    return p
  if let some (start,t) := Read.recordX "outerScope" t then
    let (p,[]) ← Read.remove .nested start t | none
    return p
  let (v,t) ← CompoundEnv.Read.outerX t
  let (p,[]) ← Read.remove .global v t | none
  return p
end JsProof.Test262.AssignmentEnv
