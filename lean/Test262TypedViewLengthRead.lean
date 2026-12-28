import Test262TypedArrayResizeEntry
import ObjectResizableView
import Test262IteratorAttemptRead

/-!
Parse initial geometry, exact setter branches and each property assertion
independently. A reference to expected must name the declared local. Each
block is closed and the final selector contains only passthrough.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout bufferId targetId target)
open TypedArrayResize (Size)
open TypedArrayFamily (Family Features)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open Resizable (Block)
open KeyedTable.Read (take text word Reader Atom)
open IteratorResize.Read (nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorAttempt.lexAll

inductive Field where
  | offset | bytes | cells
  deriving Repr, Lean.ToExpr

def Field.getter : Field → Getter
  | .offset => .byteOffset
  | .bytes => .byteLength
  | .cells => .length

inductive Formula where
  | literal (n : Nat)
  | units (count : Nat)
  deriving Repr, Lean.ToExpr

inductive Step where
  | declare (initial : Option Formula)
  | expect (field : Field) (value : Option Formula)
  | attempt (request : Size) (success failure : Option Formula)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  initial : Nat
  limit : Nat
  offset : Nat
  count : Option Nat
  instructions : List Step
  deriving Repr, Lean.ToExpr

namespace Read

def width : Reader Nat := fun t => do
  let t ← take [.word "BPE"] t
  if let some t := take [.word "*"] t then return ← nat t
  return (1,t)

def formula : Reader Formula := fun t => do
  if let some (n,t) := width t then return (.units n,t)
  let (n,t) ← nat t
  return (.literal n,t)

def size : Reader Size := fun t => do
  if let some t := take [.decimal 0] t then return (⟨0,0⟩,t)
  let (n,t) ← width t
  if let some t := take [.minus] t then
    let (k,t) ← nat t
    return (⟨n,k⟩,t)
  return (⟨n,0⟩,t)

def change (bound : Bool) : Reader (Option Formula) := fun t => do
  if let some t := take [.rc] t then return (none,t)
  guard bound
  let (x,t) ← formula (← take [.word "expected",.eq] t)
  return (some x,← take [.semi,.rc] t)

def step (bound : Bool) : Reader (Step × Bool) := fun t => do
  if let some t := take [.word "var",.word "expected"] t then
    guard (!bound)
    if let some t := take [.semi] t then return ((.declare none,true),t)
    let (x,t) ← formula (← take [.eq] t)
    return ((.declare (some x),true),← take [.semi] t)
  if let some t := take [.word "try",.lc,.word "ab",.dot,.word "resize",.lp] t then
    let (n,t) ← size t
    let (yes,t) ← change bound (← take [.rp,.semi] t)
    let (no,t) ← change bound (← take [.word "catch",.lp,.word "_",.rp,.lc] t)
    return ((.attempt n yes no,bound),t)
  let (name,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "array",.dot] t)
  let field ← match name with
    | "byteOffset" => some Field.offset
    | "byteLength" => some .bytes
    | "length" => some .cells
    | _ => none
  let t ← take [.comma] t
  let (expect,t) ← if let some t := take [.word "expected"] t then do
      guard bound
      pure (none,t)
    else do
      let (x,t) ← formula t
      pure (some x,t)
  let t ← if let some t := take [.comma] t then do
      let (_,t) ← text t
      pure t
    else some t
  return ((.expect field expect,bound),← take [.rp,.semi] t)

def steps (bound : Bool) : Nat → Tokens → Option (List Step)
  | 0,_ => none
  | n+1,t => do
    if let some [] := IteratorAttempt.Read.closing t then return []
    let ((x,next),t) ← step bound t
    return x::(← steps next n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← IteratorAttempt.Read.testResize ts
  let (helper,t) ← word (← take [.str (ascii "function"),.rp,.semi] t)
  let family ← match helper with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some .big
    | _ => none
  let (n,t) ← Read.width (← take [.lp,.word "function",.lp,.word "TA",.rp,.lc,
    .word "var",.word "BPE",.eq,.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi,
    .word "var",.word "ab",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (limit,t) ← Read.width (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let (offset,t) ← Read.width (← take [.rc,.rp,.semi,.word "var",.word "array",.eq,
    .word "new",.word "TA",.lp,.word "ab",.comma] t)
  let (count,t) ← if let some t := take [.comma] t then do
      let (n,t) ← nat t
      pure (some n,t)
    else some (none,t)
  let steps ← Read.steps false 24 (← take [.rp,.semi] t)
  guard (steps.any fun s => match s with | .expect .. => true | _ => false)
  return ⟨family,n,limit,offset,count,steps⟩
end JsProof.Test262.TypedViewLength
