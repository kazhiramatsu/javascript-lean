import ObjectIteratorDemand
import Test262KeyedScan
import Test262RealmNames

/-!
Observation grammar for synchronous direct iterators. Separate
construction from the tested expression, so a failure during creation
cannot fulfill an expectation about a later helper.next() call.
Only the empty/abrupt prefix is observed by this first profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open Iteration (Demand Record)

abbrev Tokens := Lex.Tokens

/-- A prefix ++ is admitted even after a newline. There is no postfix
production in this reader. The arrow and throw/return restrictions
are inherited from the byte scanner. -/
def lexAll (s : String) : Result Tokens := KeyedScan.lexAll s

theorem operator_boundaries (line : Bool) (cs : List Char) :
    KeyedScan.atom line '+' ('+'::cs) = some (.word "++",2,cs) ∧
    KeyedScan.atom true '=' ('>'::cs) = none ∧
    KeyedScan.atom false '=' ('>'::cs) = some (.word "=>",2,cs) :=
  ⟨rfl,rfl,rfl⟩

inductive Body where
  | getter (error : String)
  | abrupt (error : String)
  | primitive (v : Datum)
  | doneGetter (error : String) (value : Datum)
  | valueGetter (done : Bool) (error : String)
  deriving Repr, Lean.ToExpr

inductive Closer where
  | count
  | abrupt (error : String)
  deriving Repr, Lean.ToExpr

structure Definition where
  name : String
  parent : String
  next : Option Body
  close : Option Closer
  deriving Repr, Lean.ToExpr

inductive Method where
  | drop | every | filter | find | flatMap | forEach | map | reduce | some | take | toArray
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.ofName : String → Option Method
  | "drop" => .some .drop
  | "every" => .some .every
  | "filter" => .some .filter
  | "find" => .some .find
  | "flatMap" => .some .flatMap
  | "forEach" => .some .forEach
  | "map" => .some .map
  | "reduce" => .some .reduce
  | "some" => .some .some
  | "take" => .some .take
  | "toArray" => .some .toArray
  | _ => none

def Method.suspends : Method → Bool
  | .drop | .filter | .flatMap | .map | .take => true
  | _ => false

inductive Callback where
  | empty
  | constant (v : Datum)
  | emptyArray
  | identity
  | wrap
  | sum
  deriving Repr, Lean.ToExpr

inductive Argument where
  | noArgs
  | callable (code : Callback) (seed : Option Datum)
  | limit (n : Nat)
  deriving Repr, Lean.ToExpr

structure Apply where
  method : Method
  arg : Argument
  deriving Repr, Lean.ToExpr

def Apply.demand (a : Apply) : Demand :=
  match a.method,a.arg with
  | .drop,.limit n => .request n
  | .take,.limit 0 => .takeZero
  | _,_ => .request 0

def Apply.seedless (a : Apply) : Bool :=
  match a.method,a.arg with
  | .reduce,.callable _ none => true
  | _,_ => false

inductive Binding where
  | constant | mutable | update
  deriving Repr, Lean.ToExpr

inductive Setup where
  | instance (cls : String)
  | chained (cls : String) (a : Apply)
  | borrowed (next : Datum) (a : Apply)
  deriving Repr, Lean.ToExpr

inductive Probe where
  | again (localName : String) (a : Apply)
  | fresh (binding : Binding) (localName : String) (init : Setup) (invoke : Option Apply)
  | borrowed (next : Datum) (a : Apply)
  deriving Repr, Lean.ToExpr

inductive Command where
  | counter
  | error (x : String)
  | classDef (d : Definition)
  | observe (which : Probe) (error : Option String)
  | calls (n : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IteratorPlan
