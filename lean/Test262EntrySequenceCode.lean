import Test262EntryArray

/-! A finite iterator factory. The ordinary arm optionally replaces
Array.prototype[Symbol.iterator] before producing a pair. The recorded
arm closes over a label in each access and conversion hook. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Objects
open Values (Text)
open Assignments (ascii)

structure Format where
  left : Text
  right : Text
  deriving Lean.ToExpr, Repr

def Format.fill (f : Format) (value : Text) := f.left ++ value ++ f.right

structure Recording where
  first : Format
  second : Format
  toKey : Format
  keySuffix : Text
  valueSuffix : Text
  opened : Text
  tick : Text
  deriving Lean.ToExpr, Repr

inductive Form where
  | fields (key value : Text)
  | array (key value : Text)
  | labeled (label : Text)
  deriving Lean.ToExpr, Repr

structure Branch where
  replace : Bool
  entry : Form
  deriving Lean.ToExpr, Repr

structure Code where
  style : Option Recording
  cases : List Branch
  expected : Option (List Text)
  checks : List (Text × Text)
  deriving Lean.ToExpr, Repr

inductive Event where
  | opened
  | tick (n : Nat)
  | first (name : Text)
  | second (name : Text)
  | toKey (name : Text)
  deriving Repr, DecidableEq

def showEvent (r : Recording) : Event → Text
  | .opened => r.opened
  | .tick n => r.tick ++ (Nat.toDigits 10 n).map Char.toNat
  | .first name => r.first.fill name
  | .second name => r.second.fill name
  | .toKey name => r.toKey.fill name

structure Closure where
  owner : ObjectId
  label : Text
  deriving Repr

structure State where
  iterator : Option ObjectId := none
  counter : Nat := 0
  hooks : Option Closure := none
  key : Option ObjectId := none
  events : List Event := []
  invalid : Bool := false

abbrev Store := Heap State
abbrev Reply := Outcome State Objects.Value

def root := 0
def arrayProto := 1
def valuesMethod := 2
def src := 3
def factory := 4
def iteratorSymbol := 0
def conversionSymbol := 1
def token := Key.symbol iteratorSymbol
def toStringKey := Key.string (ascii "toString")
def empty : Object := {prototype := some root}

def beginState : Store :=
  let array := (Arrays.build (some root) 0 []).put token
    (.data (.object valuesMethod) true false true)
  let iterable := empty.put token (.fresh (.object factory))
  ⟨[{},array,empty,iterable,empty],{}⟩

def log (h : Store) (e : Event) : Store :=
  {h with extra := {h.extra with events := h.extra.events ++ [e]}}

theorem logged (h : Store) (e : Event) :
    (log h e).nodes = h.nodes ∧ (log h e).extra.events = h.extra.events ++ [e] := ⟨rfl,rfl⟩

def stop (h : Store) : Store := {h with extra := {h.extra with invalid := true}}

def unsupported (h : Store) : Reply := (.typeError,stop h)

def string (name : Text) : Objects.Value := .primitive (.text name)

end JsProof.Test262.EntrySequence
