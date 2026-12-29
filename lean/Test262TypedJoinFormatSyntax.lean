import Test262TypedJoin

/-!
The map callback must read the typed value at its actual index and
call Number.prototype.toString with no radix. The observer cannot
substitute the original array for the typed receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Row where
  value : Separator
  message : Bool
  deriving Lean.ToExpr, Repr

inductive Piece where
  | array (raw : Column)
  | start
  | declare
  | single
  | row (r : Row)
  | stop
  deriving Lean.ToExpr, Repr

structure Program where
  raw : Column
  rows : List Row
  deriving Lean.ToExpr, Repr

namespace Read

def numbers : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← number t
    if let some t := take [.rb] t then return ([.number x],t)
    let (xs,t) ← numbers n (← take [.comma] t)
    return (.number x::xs,t)

def start : Reader Piece := fun t => do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word "TA",.comma,.word "makeCtorArg",.rp,.lc] t
  let t ← take [.word "var",.word "sample",.eq,.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp,.word "arr",.rp,.rp,.semi] t
  return (.start,t)

def invoke (custom : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "join",.lp] t
  let t ← if custom then take [.word "separator"] t else some t
  take [.rp,.semi] t

def run (custom : Bool) : Reader Bool := fun t => do
  let t ← if custom then some t else take [.word "var"] t
  let t ← take [.word "expected",.eq,.word "arr",.dot,.word "map",.lp,.word "function",
    .lp,.word "_",.comma,.word "i",.rp,.lc,.word "return"] t
  let ⟨.word "sample",_,false⟩::t := t | none
  let t ← take [.lb,.word "i",.rb,.dot,.word "toString",.lp,.rp,.semi,.rc,.rp] t
  let t ← invoke custom t
  let t ← if custom then some t else take [.word "var"] t
  let t ← invoke custom (← take [.word "result",.eq,.word "sample"] t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma,
    .word "expected"] t
  if let some t := take [.rp,.semi] t then return (false,t)
  guard custom
  return (true,← take [.comma,.str (ascii "using: "),.plus,.word "separator",.rp,.semi] t)

def one : Reader Piece := fun t => do
  if let some t := take (binding "arr") t then
    let (xs,t) ← numbers 11 (← take [.lb] t)
    return (.array xs,← take [.semi] t)
  if let some p := start t then return p
  if let some t := take [.word "var",.word "result",.comma,.word "separator",
      .comma,.word "expected",.semi] t then return (.declare,t)
  if let some t := take [.rc,.rp,.semi] t then return (.stop,t)
  if let some t := take [.word "separator",.eq] t then
    let (d,t) ← TypedJoin.Read.separator t
    let (message,t) ← run true (← take [.semi] t)
    return (.row ⟨d,message⟩,t)
  let (false,t) ← run false t | none
  return (.single,t)

end Read
end JsProof.Test262.TypedJoinFormat
