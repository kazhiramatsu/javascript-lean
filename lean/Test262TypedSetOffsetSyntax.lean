import Test262TypedSetOffsetArgument

/-!
A var declaration creates either a sequence of ordinary literals, a
retained typed source, or a pair of retained ordinary sources. Each row
reassigns sample to a fresh view and checks its entire final column.
Numbers and BigInts in an expected array keep their source type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)

inductive Supply where
  | inlineArray
  | fixed (cells : Column)
  | pair (array record : Column)
  deriving Repr, Lean.ToExpr

inductive Operand where
  | literal (cells : Column)
  | first | second
  deriving Repr, Lean.ToExpr

structure Row where
  initial : Column
  fromArg : Operand
  offset : Arg
  expected : Column
  result : Bool
  deriving Repr, Lean.ToExpr

inductive Piece where
  | head (k : Family) (declarations : Supply)
  | source (xs : Column)
  | step (r : Row)
  | done
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Family
  how : Supply
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def cell : Reader Datum := fun t => do
  let (x,t) ← datum t
  match x with
  | .number _ | .big _ => return (x,t)
  | _ => none

def cells : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← cell t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← cells n (← take [.comma] t)
    return (x :: xs,t)

def array : Reader Column := fun t => do cells 11 (← take [.lb] t)

def create : Reader Column := fun t => do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t
  let (xs,t) ← array t
  return (xs,← take [.rp,.rp,.semi] t)

def header : Reader Piece := fun t => do
  let (k,t) ← family t
  if let some t := take [.word "var",.word "sample",.semi] t then
    return (.head k .inlineArray,t)
  let (source,t) ← array (← take (binding "src") t)
  let t ← take (binding "srcObj") (← take [.semi] t)
  let t ← take [.lc,.word "length",.colon,.decimal 2,.comma] t
  let (x,t) ← cell (← take [.str (ascii "0"),.colon] t)
  let (y,t) ← cell (← take [.comma,.str (ascii "1"),.colon] t)
  let t ← take [.rc,.semi,.word "var",.word "sample",.comma,.word "result",.semi] t
  return (.head k (.pair source [x,y]),t)

def source : Reader Piece := fun t => do
  let (xs,t) ← create (← take (binding "src") t)
  return (.source xs,t)

def operand : Reader Operand := fun t => do
  if let some t := take [.word "srcObj"] t then return (.second,t)
  if let some t := take [.word "src"] t then return (.first,t)
  let (xs,t) ← array t
  return (.literal xs,t)

end Read
end JsProof.Test262.TypedSetOffset
