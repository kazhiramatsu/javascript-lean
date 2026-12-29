import Test262IteratorDraftRealm
import ObjectIteratorZipControl
import ObjectIteratorZipKeyed
import ObjectIteratorIndexedData

/-!
Joint iteration source model. Every captured method is attached to a
concrete object. The state distinguishes a failed test assertion from an
exception of the program, including when CloseAll suppresses that exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

inductive Failure where
  | typeError
  | expected
  | test
  deriving Repr, Lean.ToExpr

inductive Reply where
  | result (done : Bool) (value : V := .undef)
  | plain
  | empty
  | raises (err : Failure)
  deriving Repr, Lean.ToExpr

structure Method where
  message : Option Text
  reply : Reply
  deriving Repr, Lean.ToExpr

inductive Source where
  | literal (next close : Method)
  | counter (name : Text) (length : Nat)
  | reenter (next : Reply) (request : Request) (busy : Bool)
  deriving Repr, Lean.ToExpr

inductive OptionMode where
  | absent
  | text (mode : Text)
  deriving Repr, Lean.ToExpr

structure Input where
  keyed : Bool
  refs : List (String × String)
  mode : OptionMode := .absent
  deriving Repr, Lean.ToExpr

inductive Expected where
  | throws (error : Failure)
  | effect
  | done (checkUndefined : Bool)
  | array (value : Nat)
  | keyed (name : String) (value : Nat)
  deriving Repr, Lean.ToExpr

inductive Action where
  | start (params : Input)
  | request (q : Request) (expected : Expected)
  | reset
  | count (n : Nat)
  | trace (expected : List Text)
  deriving Repr, Lean.ToExpr

structure Program where
  sources : List (String × Source)
  actions : List Action
  deriving Repr, Lean.ToExpr

structure TableEntry where
  self : ObjectId
  closing : Bool
  source : Source

structure State where
  vars : List (String × ObjectId) := []
  methods : List (ObjectId × TableEntry) := []
  counters : List (ObjectId × Nat) := []
  cursors : List (ObjectId × Indexed.Cursor) := []
  log : List Text := []
  invalid : Bool := false
  returns : Nat := 0
  helper : Option ObjectId := none

abbrev Memory := Helper.Memory State
abbrev Answer := Helper.Answer State

def data (h : Memory) := h.extra.data

def save (h : Memory) (d : State) : Memory :=
  {h with extra := {h.extra with data := d}}

def findId {A : Type} (id : ObjectId) : List (ObjectId × A) → Option A
  | [] => none
  | (k,v)::rs => if id = k then some v else findId id rs

def find (name : String) : List (String × ObjectId) → Option ObjectId
  | [] => none
  | (x,i)::rs => if name = x then some i else find name rs

def symbol : SymbolId := 0
def cursorNext := 10
def testProto := 11
def expectedProto := 12
def helperProto := 13
def requestFn : Request → ObjectId
  | .next => 14
  | .leave => 15

def requestKey : Request → Key
  | .next => nextKey
  | .leave => returnKey
end JsProof.Test262.IteratorZip
