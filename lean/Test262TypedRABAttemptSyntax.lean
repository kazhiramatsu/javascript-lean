import Test262IteratorAttempt

/-!
Two direct calls share a tracking view. A separate binding may name the
first result's last converted element. Its initializer distinguishes floats
from the integer and clamped constructors of testTypedArray.js.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorAttempt.lexAll

structure Layout where
  marker : String
  fold : Bool
  second : Bool
  deriving Lean.ToExpr, Repr, DecidableEq

def Layout.columns (l : Layout) : IteratorAttempt.Layout :=
  if l.fold then .fold else .basic (some l.marker)

def Layout.forResult (l : Layout) : IteratorAttempt.Layout :=
  if l.second then .basic (some "finalResult") else l.columns

def Layout.declared (l : Layout) :=
  [l.marker] ++ (if l.second then ["finalResult"] else []) ++ l.columns.expected false

structure Setup where
  checkedType : Option Text
  capacity : Nat
  layout : Layout
  helper : Bool
  deriving Lean.ToExpr, Repr

structure Program where
  setup : Setup
  shrink : Call
  grow : Call
  deriving Lean.ToExpr, Repr

def Program.core (p : Program) : IteratorAttempt.Program :=
  ⟨⟨p.setup.checkedType,p.setup.capacity,p.setup.layout.columns⟩,p.shrink,p.grow⟩

def Program.ready (p : Program) := p.core.ready

namespace Read
open IteratorAttempt.Read (names testResize items writes)

def classifier := take [.word "var",.word "NaNvalue",.eq,
  .word "isFloatTypedArrayConstructor",.lp,.word "TA",.rp,.word "?",.word "NaN",
  .colon,.decimal 0,.semi]

def layout (helper : Bool) (xs : List String) : Option Layout := do
  let x :: more := xs | none
  let fold ← match x with
    | "finalElement" | "secondElement" => some false
    | "finalNext" | "secondNext" => some true
    | _ => none
  let extra := more.head? == some "finalResult"
  guard (!extra || (helper && !fold))
  let l : Layout := ⟨x,fold,extra⟩
  guard (xs == l.declared)
  return l

def setup : Reader Setup := fun t => do
  let (kind,t) ← match testResize t with
    | none => some (none,t)
    | some t => do
      let (s,t) ← text t
      pure (some s,← take [.rp,.semi] t)
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word "TA",.rp,.lc,.word "var",.word "BPE",.eq,.word "TA",.dot,
    .word "BYTES_PER_ELEMENT",.semi] t
  let helper := classifier t
  let t ← take [.word "var",.word "buffer",.eq,.word "new",
    .word "ArrayBuffer",.lp,.word "BPE",.word "*",.decimal 3,.comma,.lc,
    .word "maxByteLength",.colon,.word "BPE",.word "*"] (helper.getD t)
  let (limit,t) ← nat t
  let (xs,t) ← names 8 (← take [.rc,.rp,.semi,.word "var",.word "sample",.eq,
    .word "new",.word "TA",.lp,.word "buffer",.rp,.semi,.word "var"] t)
  let l ← layout helper.isSome xs
  let (ys,t) ← names 5 (← take [.semi,.word "var"] t)
  guard (ys == l.columns.names ++ ["result"])
  return (⟨kind,limit,l,helper.isSome⟩,← take [.semi] t)

def branch (l : Layout) (grow caught : Bool) :
    Reader (Option IteratorAttempt.Assignments) := fun t => do
  if grow then return (none,t)
  let (marker,t) ← datum (← take [.word l.marker,.eq] t)
  let t ← take [.semi] t
  let secondary := if caught then Atom.decimal 0 else .word "NaNvalue"
  let t ← if l.second then take [.word "finalResult",.eq,secondary,.semi] t else some t
  let (bindings,t) ← writes (l.columns.expected false) [] t
  return (some ⟨some marker,bindings⟩,t)

end Read
end JsProof.Test262.TypedRABAttempt
