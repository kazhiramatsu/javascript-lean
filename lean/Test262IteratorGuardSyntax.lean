import ObjectIteratorGate
import ObjectIteratorResult
import ObjectDefineOwn
import Test262IteratorPlanRealm

/-!
Inputs for validating arguments to Iterator.prototype methods.
Only a fresh, pristine generator with no statements or a single
yield of a literal is admitted. The tiny effect log and return flag
span the whole Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorPlan.lexAll

def need : Method → Need
  | .drop | .take => .limit
  | .toArray => .none
  | _ => .function

inductive Term where
  | primitive (d : Datum)
  | maximum (plusOne : Bool)
  deriving Repr, Lean.ToExpr

inductive ConversionBody where
  | getError (error : String)
  | throwError (error : String)
  | log (label : Text) (out : Term)
  | logFunction (label : Text)
  deriving Repr, Lean.ToExpr

inductive Argument where
  | term (v : Term)
  | arrow (body : Callback)
  | plain
  | localObject
  | coercible (b : ConversionBody)
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | primitive (d : Datum)
  | localVar (name : String)
  | call (name : String)
  | logged (label : Text)
  deriving Repr, Lean.ToExpr

structure Request where
  explicit : Bool
  base : Receiver
  method : Method
  arg : Option Argument
  seed : Option Argument
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | generator (name : String) (one : Option Datum)
  | instance (name : String) (body : Option Datum)
  | create (name factory : String)
  | object
  | closed (declare value : Bool)
  | closable
  | customError
  | poison
  | effects (declare : Bool)
  | same (expected : Bool)
  | compare (expected : List Text)
  | check (request : Request) (expected : Option String)
  deriving Repr, Lean.ToExpr

def Cmd.needsArray : Cmd → Bool
  | .compare _ => true
  | _ => false

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) : Bool := p.body.any Cmd.needsArray
end JsProof.Test262.IteratorGuard
