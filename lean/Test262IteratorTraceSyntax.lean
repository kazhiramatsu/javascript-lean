import ObjectIteratorEagerLaws
import ObjectIteratorLazyLaws
import ObjectIteratorGate
import Test262IteratorPlanRealm
import ObjectArrayCreate

/-!
Small straight-line programs with independently allocated classes,
helpers, callbacks, and iterator-result objects. Expressions distinguish
the receiver from every method evaluated on the result of a previous
call. A protected invocation is distinct from its surrounding setup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorPlan.lexAll

inductive Exit where
  | raise (error : String)
  | step (done : Bool) (value : Datum)
  | empty
  deriving Repr, Lean.ToExpr

structure Action where
  increment : Option String
  exit : Exit
  deriving Repr, Lean.ToExpr

inductive Member where
  | method (action : Action)
  | getter (action : Action)
  | generator
  deriving Repr, Lean.ToExpr

structure Class where
  name : String
  next : Member
  close : Option Member
  deriving Repr, Lean.ToExpr

inductive Callback where
  | plain (body : IteratorPlan.Callback)
  | abrupt (increment : Option String) (error : String)
  deriving Repr, Lean.ToExpr

inductive Argument where
  | callback (fn : Callback) (seed : Option Datum)
  | limit (n : Nat)
  | empty
  deriving Repr, Lean.ToExpr

inductive Call where
  | request (q : Request)
  | invoke (m : Method) (arg : Argument)
  deriving Repr, Lean.ToExpr

inductive Source where
  | fresh (name : String) (pair : Bool)
  | localVar (name : String)
  | constant (d : Datum)
  deriving Repr, Lean.ToExpr

structure Expression where
  base : Source
  calls : List Call
  deriving Repr, Lean.ToExpr

inductive Command where
  | generator (values : List Datum)
  | define (cls : Class)
  | assign (binding : Binding) (x : String) (value : Expression)
  | observe (value : Expression) (expected : Option String)
  | same (x : String) (field : Option String) (expected : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IteratorTrace
