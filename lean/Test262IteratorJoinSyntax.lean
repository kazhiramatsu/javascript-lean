import Test262IteratorDraftRealm
import ObjectIteratorJoinLaws
import ObjectIteratorIndexedData
import ObjectExoticPrimitive

/-!
Typed tree for finite Script observations of Iterator.prototype.join.
Method and return behaviour are independent. Flags, counters and
text-valued logs are separate source observations. Built-ins are pristine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

inductive Conversion where
  | absent
  | raises
  | single (value : Text)
  | logged (marker result : Text)
  deriving Repr, Lean.ToExpr

inductive Item where
  | primitive (d : Datum)
  | coercible
  deriving Repr, Lean.ToExpr

inductive Next where
  | count (limit : Nat) (value : Item)
  | sequence (marker : Text) (first second : Item)
  | getter
  | getterError
  | invalid
  | raises
  deriving Repr, Lean.ToExpr

inductive Finalizer where
  | call | get | missing
  deriving Repr, Lean.ToExpr

structure Source where
  next : Next
  finish : Finalizer
  deriving Repr, Lean.ToExpr

inductive Init where
  | arrays
  | object (source : Source)
  | borrow
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | values (items : List Item)
  | direct
  | primitive (d : Datum)
  | symbol
  deriving Repr, Lean.ToExpr

inductive Expected where
  | text (value : Text)
  | testError
  | typeError
  deriving Repr, Lean.ToExpr

inductive Flag where
  | called | gotNext | calledReturn | gotReturn
  deriving Repr, Lean.ToExpr

inductive Action where
  | join (receiver : Receiver) (sep : Item) (answer : Expected)
  | counter (count : Nat)
  | flag (field : Flag) (expected : Bool)
  | effects (values : List Text)
  deriving Repr, Lean.ToExpr

structure Program where
  init : Init
  conversion : Conversion
  actions : List Action
  deriving Repr, Lean.ToExpr

structure State where
  cursor : Indexed.Cursor := ⟨none,.value,0⟩
  receiver : Option ObjectId := none
  calls : Nat := 0
  called : Bool := false
  gotNext : Bool := false
  calledReturn : Bool := false
  gotReturn : Bool := false
  effects : List Text := []
  invalid : Bool := false

abbrev Memory := Heap State
abbrev Response := Outcome State V

def nextFn := 10
def nextGet := 11
def closeFn := 12
def closeGet := 13
def textFn := 14
def coercibleId := 15
def testError := 16
def errorProto := 17

def Item.value : Item → V
  | .primitive x => .primitive x
  | .coercible => .object coercibleId
end JsProof.Test262.IteratorJoin
