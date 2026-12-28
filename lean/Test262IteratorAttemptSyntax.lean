import Test262IteratorResizeCallback
import Test262IteratorFragments

/-!
The harness runs the two callbacks on the same numeric typed array.
Keep the expectation variables from the first try or catch for the
second invocation. Distinct names in the reverse fold allow a separate
expected accumulator sequence for each call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorResize.lexAll

inductive Layout where
  | basic (marker : Option String)
  | fold
  | separate
  deriving Repr, Lean.ToExpr, DecidableEq

def Layout.markerName : Layout → Option String
  | .basic name => name
  | _ => none

def Layout.folded : Layout → Bool
  | .basic _ => false
  | _ => true

def Layout.names (l : Layout) : List String :=
  if l.folded then ["prevs","nexts","indices","arrays"] else ["elements","indices","arrays"]

def Layout.params (l : Layout) : List String :=
  if l.folded then ["prev","next","index","array"] else ["element","index","array"]

def Layout.expected (l : Layout) (grow : Bool) : List String :=
  let labels := if l.folded then ["expectedPrevs","expectedNexts","expectedIndices","expectedArrays"]
    else ["expectedElements","expectedIndices","expectedArrays"]
  match l with
  | .separate => labels.map (fun x => x ++ (if grow then "Grow" else "Shrink"))
  | _ => labels

def Layout.declared (l : Layout) :=
  l.markerName.toList ++ l.expected false ++ (if l = .separate then l.expected true else [])

structure Setup where
  resizeType : Option Text
  capacity : Nat
  layout : Layout
  deriving Repr, Lean.ToExpr

inductive Leaf where
  | scalar (d : Datum)
  | receiver
  | marker
  deriving Repr, Lean.ToExpr

structure Assignments where
  marker : Option Datum
  variables : List (String × List Leaf)
  deriving Repr, Lean.ToExpr

inductive Answer where
  | back (v : Datum)
  | index
  deriving Repr, Lean.ToExpr

structure Attempt where
  method : Method
  size : Nat
  success : Option Assignments
  failure : Option Assignments
  answer : Answer
  seed : Option Datum
  deriving Repr, Lean.ToExpr

inductive Vector where
  | variableRef (name : String)
  | immediate (items : List Leaf)
  deriving Repr, Lean.ToExpr

inductive Check where
  | list (xs : Vector)
  | literal (v : Datum)
  | last (name : String)
  deriving Repr, Lean.ToExpr

structure Assertions where
  arguments : List Vector
  result : Check
  deriving Repr, Lean.ToExpr

structure Call where
  attempt : Attempt
  assertions : Assertions
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  shrink : Call
  grow : Call
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IteratorAttempt
