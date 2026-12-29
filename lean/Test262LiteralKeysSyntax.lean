import Test262LiteralMethod
import Test262ComputedCoerceConvert
import ObjectKeys

/-!
The object is not published to the outer variable while evaluation of its property list is suspended. A bare yield occupies the key position. A resumed value is distinct from the value of the outer variable named yield.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
abbrev V := Objects.Value
abbrev Tokens := Runtime.Tokens

def lex := LiteralMethod.lex

structure Reading where
  whereKey : Text
  whereValue : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | binding (gen : Bool) (value own : Text)
  | resume (gen : Bool) (outer sent absent own : Text)
  | raised (gen : Bool)
  | accessor (name first second field1 field2 read expected write last : Text)
      (generator : Bool)
  | has (getName setName actual expected written final : Text)
  | expression (a b c : Nat) (d : Text) (x y z : Nat) (w : Text)
  | counter (start count want : Nat) (slots : List Reading)
  | convert (initial newValue name expected : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def looseOnly : Program → Bool
  | .binding .. | .resume .. | .expression .. | .accessor _ _ _ _ _ _ _ _ _ false => true
  | _ => false

inductive Action where
  | empty | getter (v : Text) | setter | coerce (assign result : Text)
  deriving Repr

inductive Event where
  | method (id : ObjectId) (k : LiteralMethod.Kind) (name : Text)
  | converted (id : ObjectId) (before after : V)
  | increment (key : Bool) (next : Nat)
  | data (name : Text) (v : V)
  | throwKey (id : ObjectId)
  | call (id receiver : ObjectId) (args : List V)
  | readName (value : Text)
  | yieldPoint (v : V)
  | received (v : V)
  | published (id : ObjectId)
  | completed (v : V)
  deriving Repr, DecidableEq

structure State where
  methods : Registry Action := []
  shared : V := .undef
  counter : Nat := 0
  outer : Text := []
  visible : V := .undef
  errors : List ObjectId := []
  trace : List Event := []
  valid : Bool := true

abbrev Store := Heap State

def testErrorProto := LiteralMethod.baseNodes.length
def initial (extra : State := {}) : Store := {nodes := LiteralMethod.baseNodes ++ [fresh],extra}
def log (h : Store) (e : Event) : Store :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [e]}}

def text (s : Text) : V := .primitive (.text s)

inductive Source where
  | primitive (x : Prim)
  | identifier
  | member (obj : ObjectId) (key : Text)
  | object (id : ObjectId)
  | increment
  | raise
  deriving Repr

inductive Entry where
  | method (generator : Bool)
  | getter (value : Text)
  | setter
  | value (v : V)
  | shared
  | increment
  deriving Repr

inductive Instr where
  | put (name : Source) (entry : Entry)
  | pause (v : Prim) (pending : Option Entry)
  | publish
  | finish (returnObject : Bool)
  deriving Repr

end JsProof.Test262.LiteralKeys
