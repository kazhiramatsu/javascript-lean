import Test262AsyncPromiseFinallyCall
import Test262PromiseExecutorConstructor
import ObjectAccess

/-!
Synchronous Promise.prototype operations. A trial keeps its actual receiver, property layout, supplied arguments and observations. The queue tracks native subscriptions. Objects.Heap retains getter calls and abrupt state changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId Key Completion)
open Values

abbrev Val := Objects.Value
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

-- Object identities are scoped to one invocation. Nodes used only as
-- opaque handles are reserved along with the reachable property holders.
def target : ObjectId := 0
def wrapped : ObjectId := 1
def proto : ObjectId := 2
def native : ObjectId := 3
def carrier : ObjectId := 4
def subclass : ObjectId := 5
def fails : ObjectId := 6
def ordinary : ObjectId := 7
def getter : ObjectId := 8
def poison : ObjectId := 9
def watch : ObjectId := 10
def thrower : ObjectId := 11
def builtin : ObjectId := 12
def original : ObjectId := 13
def thenFinally : ObjectId := 14
def catchFinally : ObjectId := 15
def payload : ObjectId := 16
def errorId : ObjectId := 17
def initialArg : ObjectId := 18
def otherArg : ObjectId := 19
def child : ObjectId := 20
def derivedProto : ObjectId := 21
def executor : ObjectId := 22
def objectProto : ObjectId := 23
def wrapperProto : ObjectId := 24

def number (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))
def bool (b : Bool) := Objects.Value.primitive (.flag b)
def undef := Objects.Value.primitive .undef
def chars (s : String) := (JsProof.bytes s).map Char.toNat

def thenKey := Key.string (chars "then")
def ctorKey := Key.string (chars "constructor")
def speciesKey := Key.symbol 0

inductive Method where
  | recover | cleanup | chain | absentStatic | speciesGetter
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Target where
  | plain | pending | fulfilled (result : Datum) | prototype | proxy | inherited
  | primitive (v : Val)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Ctor where
  | inherited | deleted | data (v : Val) | accessor | custom | replace
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Member where
  | inherited | data (v : Val) | accessor | capture | counter | throws
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ErrorClass where
  | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Check where
  | typeName (expected : Text)
  | raises (err : ErrorClass)
  | called (n : Nat)
  | receiver
  | count (n : Nat)
  | argument (second : Bool) (v : Val)
  | returned
  | wrapperType (second : Bool) (expected : Text)
  | distinct (second : Bool)
  | length (second : Bool) (n : Nat)
  | display (second : Bool) (s : Text)
  | isConstructor (second : Bool) (expected : Bool)
  | construct (second : Bool) (err : ErrorClass)
  | marked (expected : Bool)
  | resultOf (ctor : Nat)
  | thisOf (ctor : Nat)
  | constructorType (expected : Text)
  | constructorArity (n : Nat)
  | speciesThis
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trial where
  method : Method
  base : Target
  ctor : Ctor := .inherited
  member : Member := .inherited
  args : List Val := []
  tests : List Check := []
  deriving Repr, Lean.ToExpr

structure File where
  trials : List Trial
  deriving Repr, Lean.ToExpr

inductive Event where
  | read (key : Key) (receiver : Val)
  | access (fn : Nat) (receiver : Val)
  | invoke (fn : Nat) (receiver : Val) (args : List Val)
  | create (ctor receiver : Nat) (args : List Val)
  | registered (next : Nat)
  | restore (id : Nat) (key : Key)
  deriving Repr, DecidableEq

structure Registration where
  result : Nat
  fulfilled : Val
  rejected : Val
  deriving Repr

abbrev Ledger := Async.State Registration

structure Effects where
  trace : List Event := []
  ledger : Ledger := {}
  captures : Option (Val × Val) := none
  deriving Repr

abbrev Heap := Objects.Heap Effects
abbrev ResultOf (α : Type) := Option (Objects.Outcome Effects α)
abbrev End := Objects.Outcome Effects Val

end JsProof.Test262.PromiseLift
