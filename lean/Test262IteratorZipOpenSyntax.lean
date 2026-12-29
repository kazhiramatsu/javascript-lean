import Test262IteratorZipRun
import ObjectProxyDispatch

/-!
Synchronous acquisition probes. The script specifies the existing
open records, a source or padding protocol, and a separate expected
exception and complete sequence of observable calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto answer log stuck)
open IteratorDraft (ctor arrayProto valuesId)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

structure Subject where
  name : String
  next : IteratorZip.Method
  close : IteratorZip.Method
  getter : Bool
  deriving Repr, Lean.ToExpr

inductive Bad where
  | text (s : Text)
  | iteratorGetter
  | iteratorCall
  | nextGetter
  deriving Repr, Lean.ToExpr

inductive PaddingNext where
  | method (body : IteratorZip.Method)
  | doneGetter (unexpected : Text)
  | valueGetter
  deriving Repr, Lean.ToExpr

inductive Padding where
  | iterable (early : Bool) (advance : PaddingNext) (finish : IteratorZip.Method)
  | keyed (a b c : IteratorZip.Method)
  deriving Repr, Lean.ToExpr

inductive Input where
  | order (iterator mode padding : Text) (arg : Datum)
  | outer (advance finish : Text) (bad : Option Bad)
  | keyed (bad : Bad)
  | property (index : Nat)
  | descriptor (property : Text)
  | padding (mode : Text) (body : Padding)
  deriving Repr, Lean.ToExpr

def Input.isKeyed : Input → Bool
  | .order .. | .outer .. | .padding _ (.iterable ..) => false
  | _ => true

structure Probe where
  input : Input
  expected : Option IteratorZip.Failure
  trace : List Text
  deriving Repr, Lean.ToExpr

structure Program where
  subjects : List Subject
  probes : List Probe
  deriving Repr, Lean.ToExpr

inductive Body where
  | returnsSelf
  | returnsValue (v : V)
  | literal (reply : IteratorZip.Reply)
  | outer (cursor : ObjectId) (abort : Bool)
  | result (obj : Object)

structure Closure where
  tag : Option Text
  body : Body

inductive Slot where
  | data (v : V)
  | getter (fn : Closure)
  | method (fn : Closure)

structure Builder where
  heap : Memory
  functions : List (ObjectId × Closure) := []

structure Trap where
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId
  failure : Text

structure Site where
  builder : Builder
  source : ObjectId
  options : V := .undef
  trap : Option Trap := none
end JsProof.Test262.IteratorZipOpen
