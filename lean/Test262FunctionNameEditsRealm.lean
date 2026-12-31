import Test262FunctionStorage
import Test262Methods

/-! Name metadata and pristine ordinary data paths. Function.prototype
has its own empty name. The functions stored at apply, call, forEach
and some carry their §18 name data and point back to that prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)
open FunctionSurface (intrinsic info str)

def method (s : String) : Object :=
  {prototype:=some parent, properties:=[(infoName,info (str s))]}

def base : Store :=
  ⟨[{properties:=[(key "hasOwnProperty",intrinsic 2)]},
    {prototype:=some 0,properties:=[(infoName,info (str "")),
       (key "apply",intrinsic 3),(key "call",intrinsic 4)]},
    method "hasOwnProperty",method "apply",method "call",method "forEach",method "some",
    method "Object",
    {prototype:=some 0,properties:=[(key "forEach",intrinsic 5),(key "some",intrinsic 6)]},
    (method "Array").put (key "prototype") (.data (.object 8) false false false),
    (method "Function").put (key "prototype") (.data (.object 1) false false false)],()⟩

def f := base.nodes.length
def initial := (FunctionStorage.fresh base (some "f") "" []).2

theorem declared : base.node f = none ∧
    initial.node f = some (FunctionStorage.closure (some "f") "" []) ∧
    ∀ i o, base.node i = some o → initial.node i = some o :=
  FunctionStorage.allocated rfl

def table (global label : String) (n : Nat) :=
  Test262.Properties.lookup (Test262.Properties.standard global)
    ⟨[global,"prototype",label],"name",none,false,false,true⟩ =
    some ⟨⟨[global,"prototype"],label,label,n⟩,.name⟩

def Tables :=
  table "Function" "apply" 2 ∧ table "Function" "call" 1 ∧
  table "Array" "forEach" 1 ∧ table "Array" "some" 1

theorem tables : Tables := ⟨by rfl',by rfl',by rfl',by rfl'⟩

inductive Target where
  | object | plain | apply | call | forEach | someValue
  deriving Lean.ToExpr

def Target.place : Target → Option (ObjectId × String)
  | .apply => some (10,"apply")
  | .call => some (10,"call")
  | .forEach => some (9,"forEach")
  | .someValue => some (9,"some")
  | _ => none

end JsProof.Test262.FunctionNameEdits
