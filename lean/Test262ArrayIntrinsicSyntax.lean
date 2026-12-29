import Test262ObjectTagCommands
import Test262TypedCallbackSyntax
import ObjectArrayJoinDispatch

/-!
The source distinguishes an own join value from an inherited tag.
Only the indicated constructors are available. The variable names in
the revocation experiment are bound by one complete declaration block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

inductive Property where
  | primitive (d : Datum)
  | symbol | fresh
  deriving Repr, Lean.ToExpr

inductive Source where
  | literal (v : Property)
  | tagged (s : Text)
  | empty | managed | arguments | json
  | construct (n : Native)
  | proxy (function : Bool)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | same (s : Text)
  | throws (test : Bool)
  deriving Repr, Lean.ToExpr

inductive Edit where
  | regexp (s : Text) | boxed (s : Text) | json (s : Text)
  | eraseSet | throwing
  deriving Repr, Lean.ToExpr

inductive Command where
  | start | arm
  | invoke (arg : Source) (expect : Expect)
  | edit (e : Edit)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | remove
  | action (c : Command)
  deriving Repr, Lean.ToExpr

structure Program where
  tests : List Command
  deriving Repr, Lean.ToExpr

namespace Read

def tag : Parts := [.word "Symbol",.dot,.word "toStringTag"]
def tagged : Parts := [.lb,.word "Symbol",.dot,.word "toStringTag",.rb]

def property : Reader Property := fun t => do
  if let some u := take [.lc,.rc] t then return (.fresh,u)
  if let some u := take [.word "Symbol",.lp,.rp] t then return (.symbol,u)
  let (d,t) ← datum t
  return (.primitive d,t)

def object : Reader Source := fun t => do
  if let some u := take [.rc] t then return (.empty,u)
  if let some u := take tagged t then
    let (s,t) ← text (← take [.colon] u)
    return (.tagged s,← take [.rc] t)
  let (v,t) ← property (← take [.word "join",.colon] t)
  return (.literal v,← take [.rc] t)

def fresh : Reader Source := fun t => do
  if let some u := take [.word "Proxy",.lp] t then
    let (kind,u) ← (do
      if let some v := take [.lp,.rp,.arrow,.lc,.rc] u then return (true,v)
      return (false,← take [.word "new",.word "Date"] u))
    return (.proxy kind,← take [.comma,.lc,.rc,.rp] u)
  let (x,t) ← word t
  let n ← ObjectTag.native x
  match n with
  | .error | .boolean | .number | .string | .date | .regexp | .map | .set =>
    return (.construct n,t)
  | _ => none

def source : Reader Source := fun t => do
  if let some u := take [.word "proxy"] t then return (.managed,u)
  if let some u := take [.word "JSON"] t then return (.json,u)
  if let some u := take [.lc] t then return ← object u
  if let some u := take [.word "new"] t then return ← fresh u
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t
  return (.arguments,← take [.word "arguments",.semi,.rc,.rp,.lp,.rp] t)

def borrow : Parts := [.word "Array",.dot,.word "prototype",.dot,.word "toString",.dot,.word "call",.lp]

def assertion (t : Tokens) : Option Command := do
  if let some u := take same t then
    let (arg,u) ← source (← take borrow u)
    let (s,t) ← text (← take [.rp,.comma] u)
    let [] ← finish t | none
    return .invoke arg (.same s)
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  guard (err == "TypeError" || err == "Test262Error")
  let t ← take [.comma,.lp,.rp,.arrow,.lc] t
  let (arg,t) ← source (← take borrow t)
  let [] ← take [.rp,.semi,.rc,.rp,.semi] t | none
  return .invoke arg (.throws (err == "Test262Error"))

end Read
end JsProof.Test262.ArrayIntrinsic
