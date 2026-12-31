import Test262FunctionNameEditsSource

/-! String literals and captured originals are distinct. Borrowed data checks read their own fresh descriptor. Neither helper returns an inspected value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

inductive Expected where
  | string (s : Text)
  | boolean (b : Bool)
  deriving Lean.ToExpr

def Expected.val : Expected → V
  | .string s => .primitive (.text s)
  | .boolean b => flag b

inductive Field where
  | writable | enumerable | configurable | value
  deriving Lean.ToExpr

def Field.toKey : Field → Key
  | .writable => key "writable"
  | .enumerable => key "enumerable"
  | .configurable => key "configurable"
  | .value => key "value"

structure Query where
  source : Target
  field : Field
  expected : Expected
  deriving Lean.ToExpr

inductive Wanted where
  | captured | literal (s : Text)
  deriving Lean.ToExpr

def Wanted.val (before : V) : Wanted → V
  | .captured => before
  | .literal s => .primitive (.text s)

structure Helper where
  first : Text
  seen : Wanted
  deleted : Bool
  inherited : Wanted
  own : Bool
  second : Text
  readback : Wanted
  replacement : Text
  result : Wanted
  deriving Lean.ToExpr

structure Invocation where
  strict : Bool
  target : Target
  deriving Lean.ToExpr

structure Program where
  sloppy : Helper
  strict : Helper
  queries : List Query
  direct : Text
  expected : Text
  invocations : List Invocation
  deriving Lean.ToExpr

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

end JsProof.Test262.FunctionNameEdits
