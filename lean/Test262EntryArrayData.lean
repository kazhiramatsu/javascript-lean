import ObjectFromEntriesLaws
import ObjectIteratorIndexedData
import ObjectExoticPrimitive
import Test262Descriptor

/-! Dense outer arrays of pairs, wrapped strings, and primitive string
entries. The private source syntax supplies primitive values and a
single optional local key. Symbols are independent of well-known
identities. Constructor payloads and unrelated methods stay hidden. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Values (Text)
open Assignments (ascii)
abbrev V := Objects.Value

inductive Init where
  | plain
  | symbol (name : String)
  | hint (name : String) (expected result : Text)
  | poison (key : Text)
  deriving Lean.ToExpr, Repr

inductive Entry where
  | pair (key value : V)
  | wrapped (units : Text)
  | primitive (units : Text)
  deriving Lean.ToExpr, Repr

inductive Test where
  | read (key : Objects.Key) (value : V)
  | count (n : Nat)
  | names (xs : List Text)
  | prototype
  deriving Lean.ToExpr, Repr

inductive Code where
  | missing (api : Text)
  | rejected (api : Text) (entries : List Entry)
  | inspect (init : Init) (entries : List Entry) (tests : List Test)
  | verify (entries : List Entry) (name : String) (expected : DescriptorScripts.Statement)
  deriving Lean.ToExpr, Repr

inductive Support where
  | base | property | compare
  deriving Lean.ToExpr, Repr, DecidableEq

structure State where
  cursor : Option Iteration.Indexed.Cursor := none
  instanceId : Option ObjectId := none
  converted : Nat := 0
  invalid : Bool := false

abbrev Store := Heap State
abbrev Reply := Outcome State V

def root := 0
def arrayProto := 1
def iteratorProto := 2
def stringProto := 3
def valuesId := 4
def nextId := 5
def landing := 6
def converter := 7
def forbidden := 8
def apiId := 9
def objectId := 10
def apiKey := Objects.Key.string (ascii "fromEntries")

def iteratorSymbol := 0
def conversionSymbol := 1
def userSymbol := 2

def Init.variableName : Init → Option String
  | .symbol x | .hint x .. => some x
  | _ => none

def Init.key : Init → Option V
  | .symbol _ => some (.symbol userSymbol)
  | .hint .. => some (.object landing)
  | _ => none

theorem symbol_separation : userSymbol ≠ iteratorSymbol ∧ userSymbol ≠ conversionSymbol ∧
    iteratorSymbol ≠ conversionSymbol := ⟨by decide,by decide,by decide⟩

def stop (h : Store) : Store := { h with extra := {h.extra with invalid := true} }

def unsupported (h : Store) : Reply := (.typeError,stop h)

end JsProof.Test262.EntryArray
