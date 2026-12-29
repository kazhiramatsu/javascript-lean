import Test262IteratorZipRun
import ObjectIteratorZipConsumer
import ObjectStringIterator
import ObjectDelete

/-!
Finite array, boxed string and ordinary keyed inputs. A getter may
modify the same object's later descriptors between key enumeration
and the corresponding descriptor checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

inductive Edit where
  | none
  | delete (k : Key)
  | enumerable (k : Key) (visible : Bool)
  | addNull (k : Key)
  deriving Repr, Lean.ToExpr

structure Getter where
  tag : Option Text
  edit : Edit
  result : Option (List V)
  deriving Repr, Lean.ToExpr

inductive Source where
  | array (items : List V)
  | boxed (s : Text)
  | omitted
  | getter (body : Getter)
  deriving Repr, Lean.ToExpr

structure Column where
  name : Key
  source : Source
  writable : Bool := true
  enumerable : Bool := true
  configurable : Bool := true
  deriving Repr, Lean.ToExpr

inductive Parent where
  | root | absent | raises (k : Key)
  deriving Repr, Lean.ToExpr

inductive Input where
  | positional (sources : List Source) (keyed : Bool)
  | named (parent : Parent) (fields : List Column)
  deriving Repr, Lean.ToExpr

def Input.keyed : Input → Bool
  | .positional _ b => b
  | .named .. => true

inductive Control where
  | create
  | next (n : Nat) (exhaust : Bool)
  | collect
  deriving Repr, Lean.ToExpr

inductive Check where
  | trace (log : List Text)
  | length (n : Nat)
  | distinct (a b : Nat)
  | keys (i : Nat) (ks : List Key) (own : Bool)
  | allKeys (ks : List Key)
  | values (i : Nat) (vs : List V) (array : Bool)
  | field (i : Nat) (k : Key) (value : V)
  | contains (i : Nat) (k : Key) (expected : Bool)
  | matrix
  | plain (expected : List (Key × V))
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  drive : Control
  checks : List Check
  deriving Repr, Lean.ToExpr

inductive Cursor where
  | array (c : Indexed.Cursor)
  | text (c : Strings.Iteration.Cursor)

structure State where
  cursors : List (ObjectId × Cursor) := []
  strings : List (ObjectId × Text) := []
  getters : List (ObjectId × Getter) := []
  log : List Text := []
  invalid : Bool := false

abbrev Memory := Helper.Memory State
abbrev Answer := Helper.Answer State

def data (h : Memory) := h.extra.data
def save (h : Memory) (d : State) : Memory := {h with extra := {h.extra with data := d}}
def stuck (h : Memory) : Answer := (.typeError,save h {data h with invalid := true})

def iteratorMethod := 16
def stringProto := 17
def stringIterator := 18
def stringCursor := 19
def stringNext := 20
def arrayConstructor := 21

def initial : Memory :=
  let h := IteratorZip.initial
  let proto := ((h.node IteratorDraft.base).getD {}).put
    (.symbol symbol) (.data (.object iteratorMethod) true false true)
  let h := h.setNode IteratorDraft.base proto
  let sp := root.put (.symbol symbol) (.data (.object stringIterator) true false true)
  let si : Object := {prototype := some IteratorDraft.base,properties := [hidden "next" (.object stringNext) true]}
  ⟨h.nodes ++ [routine,sp,routine,si,routine,routine],⟨.suspendedStart,{}⟩⟩
end JsProof.Test262.IteratorZipRows
