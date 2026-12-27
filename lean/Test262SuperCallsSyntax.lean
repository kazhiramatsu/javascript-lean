import Test262SuperErrorsUnbound
import Test262ProtoRealmSelection
import Test262ConstructorCalls
import Test262Globals
import ObjectArguments

/-!
A closed core of derived-class construction. Distinguish the arguments
supplied to Reflect.construct, the list supplied to super, and the
observed arguments length and entries. All are read independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, Lean.ToExpr

def Triple.values (x : Triple) : List V := [num x.a,num x.b,num x.c]

structure Forward where
  passed : Triple
  outer : Triple
  length : Nat
  entries : Triple
  deriving Repr, Lean.ToExpr

inductive Failure where
  | argument | construction | invalid | duplicate
  deriving Repr, Lean.ToExpr

inductive Observe where
  | expression | bound
  deriving Repr, Lean.ToExpr

inductive Program where
  | failed (site : Failure) (expected : Expected)
  | replace (what : Observe)
  | forward (data : Forward)
  | otherRealm (expected : ProtoRealm.Origin)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)
open SuperErrors.Read (caught handler attempt throwing)

def start (name parent : String) := take [.word "class",.word name,.word "extends",.word parent,
  .lc,.word "constructor",.lp,.rp,.lc]
def finish := take [.rc,.rc]
def parent := take [.word "function",.word "Parent",.lp,.rp,.lc]
def call := take [.word "super",.lp,.rp,.semi]
def wrap (name : String) := take [.word "try",.lc,.word "new",.word name,.lp,.rp,.semi,.rc,
  .word "catch",.lp,.word "_",.rp,.lc,.rc]
def child := take [.word "new",.word "Child",.lp,.rp,.semi]
def same (x y : String) (t : Tokens) : Option Tokens := do
  assertionEnd (← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma,.word y] t)

def thrown (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  sameLine t
  take [.word "thrown",.semi,.rc] t

def identity (inArgs : Bool) (t : Tokens) : Option Program := do
  let t ← throwing t
  let t ← if inArgs then do
      let t ← take [.word "var",.word "thrower",.eq,.word "function",.lp,.rp,.lc] t
      let t ← caught (← take [.semi] (← thrown t))
      let t ← attempt (← start "C" "Object" t)
      take [.word "super",.lp,.word "thrower",.lp,.rp,.rp,.semi] t
    else do
      let t ← thrown (← parent (← caught t))
      call (← attempt (← start "Child" "Parent" t))
  let t ← wrap (if inArgs then "C" else "Child") (← finish (← handler t))
  let [] ← same "caught" "thrown" t | none
  return .failed (if inArgs then .argument else .construction) .identity

def custom (t : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "var",.word "customThisValue",.eq,.lc,.rc,.semi,.word "var"] t)
  let t ← take [.word "return"] (← parent (← take [.semi] t))
  sameLine t
  let t ← start "Child" "Parent" (← take [.word "customThisValue",.semi,.rc] t)
  let (choice,t) ← match name with
    | "value" => do
      let t ← call (← take [.word name,.eq] t)
      some (Observe.expression,t)
    | "boundThisValue" => do
      let t ← take [.word name,.eq,.word "this",.semi] (← call t)
      some (Observe.bound,t)
    | _ => none
  let [] ← same name "customThisValue" (← child (← finish t)) | none
  return .replace choice

def double (t : Tokens) : Option Program := do
  let t ← take [.rc] (← parent (← caught t))
  let t ← call (← start "Child" "Parent" t)
  let t ← finish (← handler (← call (← attempt t)))
  return .failed .duplicate (← SuperErrors.Read.assertion (← child t))

def invalid (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "evaluatedArg",.eq,.word "false",.semi] t
  let t ← attempt (← start "C" "Object" (← caught t))
  let t ← finish (← handler (← take [.word "super",.lp,.word "evaluatedArg",.eq,
    .word "true",.rp,.semi] t))
  let t ← wrap "C" (← take [.word "Object",.dot,.word "setPrototypeOf",.lp,
    .word "C",.comma,.word "parseInt",.rp,.semi] t)
  let t ← assertionEnd (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word "caught",.comma,.str (GeneratorMeta.ascii "object")] t)
  let (name,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,.word "caught",.dot,
    .word "constructor",.comma] t)
  let [] ← assertionEnd (← take [.word "assert",.lp,.word "evaluatedArg"] (← assertionEnd t)) | none
  match name with
  | "TypeError" => return .failed .invalid .type
  | "ReferenceError" => return .failed .invalid .reference
  | _ => none

end Read
end JsProof.Test262.SuperCalls
