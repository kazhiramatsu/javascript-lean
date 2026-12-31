import Test262FunctionComputedNameNumber

/-! Only the metadata observable from empty functions, empty classes and simple methods is retained. The async flag affects syntax but not name inference. No functions or generators are resumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (FunctionValue Role Channel)

inductive Form where
  | fn (asyncFlag generator : Bool) (explicit : Bool)
  | arrow (asyncFlag : Bool)
  | classValue (explicit : Bool)
  | method (asyncFlag generator : Bool)
  | getter | setter
  deriving Lean.ToExpr

def Form.role : Form → Role
  | .getter => .getter
  | .setter => .setter
  | _ => .data

def Form.code : Form → FunctionValue
  | .fn _ gen named => ⟨if gen then .generator else .regular,
      if named then some "F" else none,[],true⟩
  | .arrow _ => ⟨.arrow,none,[],true⟩
  | .classValue named => ⟨.classValue,if named then some "C" else none,[],true⟩
  | .method _ gen => ⟨if gen then .generator else .regular,none,[],true⟩
  | .getter => ⟨.regular,none,[],true⟩
  | .setter => ⟨.regular,none,[⟨"x",none⟩],true⟩

def Form.isField : Form → Bool
  | .arrow _ => true
  | _ => false

structure Entry where
  label : Label
  form : Form
  deriving Lean.ToExpr

def Entry.member (e : Entry) :=
  FunctionMetadata.member false e.form.role e.label.units e.form.code

inductive Location where
  | object | prototype | constructedObject
  deriving Lean.ToExpr

structure Query where
  owner : Location
  label : Label
  channel : Channel
  expected : Text
  deriving Lean.ToExpr

structure Program where
  objectEntries : List Entry
  objectChecks : List Query
  classEntries : List Entry
  classChecks : List Query
  deriving Lean.ToExpr

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

end JsProof.Test262.FunctionComputedName
