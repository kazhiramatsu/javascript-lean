import Test262IteratorResizeEditHelpers
import Test262TypedGetterObserve
import ObjectTypedRegionLaws
import Test262CompoundNumbers

/-!
Byte-based resize scripts. Keep typed-array elements distinct from buffer
bytes. The syntax for a stored array always fixes the declaration before
the first resize. All tests enumerate the same helper roster, preserving
the order of observations even when several constructors share a width.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorResizeEdit.lexAll

inductive Amount where
  | plain (n : Nat)
  | scaled (n : Nat)
  | offset
  | difference (n : Nat)
  | divided (n : Nat) (minusOffset : Bool)
  | saved (timesWidth : Bool)
  deriving Lean.ToExpr, Repr

structure Check where
  getter : Getter
  expected : Amount
  deriving Lean.ToExpr, Repr

inductive Body where
  | simple (tests : List Check)
  | floored (n : Nat) (minusOffset : Bool) (tests : List Check)
  | branch (width : Nat) (yes no : List Check)
  deriving Lean.ToExpr, Repr

inductive Next where
  | bytes (n : Nat)
  | plusOffset (n : Nat)
  deriving Lean.ToExpr, Repr

structure Round where
  size : Next
  body : Body
  deriving Lean.ToExpr, Repr

structure Example where
  start : Amount
  count : Option Nat
  test : Check
  deriving Lean.ToExpr, Repr

inductive Plan where
  | fixed (start span : Nat) (first : Body) (updates : List Round)
  | tracking (start : Nat) (first : Body) (updates : List Round)
  | views (early : List Example) (offset : Nat) (late : List Example)
  | prototypes (size count : Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  initial : Nat
  maximum : Nat
  plan : Plan
  deriving Lean.ToExpr, Repr

def Program.tracking (p : Program) : Bool :=
  match p.plan with
  | .tracking .. | .prototypes .. => true
  | _ => false

namespace Read
def ctorLoop : List KeyedTable.Read.Atom :=
  [.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",.rp,.lc]

def same (who : String) : List KeyedTable.Read.Atom :=
  [.word "assert",.dot,.word "sameValue",.lp,.word who,.dot]

def property : Reader Getter := fun t => do
  let (s,t) ← word t
  match s with
  | "length" => return (.length,t)
  | "byteLength" => return (.byteLength,t)
  | "byteOffset" => return (.byteOffset,t)
  | _ => none

def fraction (who : String) (allowOffset : Bool) : Reader (Nat × Bool) := fun t => do
  if let some t := take [.lp] t then
    guard allowOffset
    let (n,t) ← nat t
    return ((n,true),← take [.minus,.word "offset",.rp,.word "/",.word who,.dot,
      .word "BYTES_PER_ELEMENT"] t)
  let (n,t) ← nat t
  return ((n,false),← take [.word "/",.word who,.dot,.word "BYTES_PER_ELEMENT"] t)

def amount (who : String) (allowOffset : Bool) (localName : Option String) :
    Reader Amount := fun t => do
  if let some s := localName then
    if let some tail := take [.word s] t then
      if let some rest := take [.word "*",.word who,.dot,.word "BYTES_PER_ELEMENT"] tail then
        return (.saved true,rest)
      return (.saved false,tail)
  if let some tail := take [.word "offset"] t then
    guard allowOffset
    return (.offset,tail)
  if let some ((n,off),tail) := fraction who allowOffset t then
    return (.divided n off,tail)
  let (n,t) ← nat t
  if let some tail := take [.minus,.word "offset"] t then
    guard allowOffset
    return (.difference n,tail)
  if let some tail := take [.word "*",.word who,.dot,.word "BYTES_PER_ELEMENT"] t then
    return (.scaled n,tail)
  return (.plain n,t)

def check (who basis : String) (allowOffset : Bool) (localName : Option String) :
    Reader Check := fun t => do
  let (k,t) ← property (← take (same who) t)
  let (a,t) ← amount basis allowOffset localName (← take [.comma] t)
  return (⟨k,a⟩,← take [.rp,.semi] t)

end Read
end JsProof.Test262.TypedRABLength
