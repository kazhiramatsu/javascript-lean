import Test262DataViewDirectRealm

/-! Ordinary calls and constructor calls share the same argument
evaluation. An explicit undefined length and an omitted length are
the same after operand evaluation. The offset conversion is separate. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews
open DataViewRange (Hook Arg)
open DataViewBytes (Atom)

abbrev lexAll := DataViewNumericScan.lexAll

structure Request where
  construct : Bool
  base : Base
  offset : Option Atom
  length : Option Atom
  deriving Repr, Lean.ToExpr

inductive Init where
  | empty
  | base (v : Base)
  | int8
  | poison (key : Hook)
  | method (key : Hook) (ret : SearchScripts.Scalar)
  deriving Repr, Lean.ToExpr

inductive Check where
  | typeOf
  | extensible
  | intrinsicParent
  | inherited (name : String)
  | parent (name : String)
  | slot (name : String) (which : Getter)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | value (arg : Arg)
  | constructor | prototype | functionProto
  deriving Repr, Lean.ToExpr

inductive Thrown where
  | type | range | test
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (name : String) (fresh : Bool) (init : Init)
  | view (name : String) (fresh : Bool) (request : Request)
  | abrupt (error : Thrown) (request : Request)
  | check (what : Check) (expected : Expected)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def observes : Statement → Bool
  | .abrupt .. | .check .. => true
  | _ => false

-- Scripts using only ordinary numerical view creation and plain
-- accessor assertions stay in the existing range reader.
def direct : Statement → Bool
  | .bind _ _ (.base (.buffer true _)) | .bind _ _ (.method ..) => true
  | .check (.slot ..) _ => false
  | .abrupt .. | .check .. => true
  | _ => false

end JsProof.Test262.DataViewDirect
