import Test262ThrowerIntrinsic
import Test262FunctionStorage

/-! In this projection of the pristine realm, Object.prototype has no
caller property. The shared thrower and the function prototype occupy
their usual slots. The other function objects supply identities only.
ES5 §10.6 used to install caller on strict arguments as well. ECMA-262
§10.4.4.6 installs only callee as the restricted accessor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)

inductive Fn where
  | strictOne
  | sloppy
  | strictTwo
  deriving Lean.ToExpr

def Fn.id : Fn → ObjectId
  | .strictOne => 6
  | .sloppy => 7
  | .strictTwo => 8

def Fn.strict : Fn → Bool
  | .sloppy => false
  | _ => true

def fn : Object := {prototype := some parent}

def base : Store :=
  ⟨[PrototypeGlobals.objectPrototype,PrototypeGlobals.functionPrototype,fn,fn,fn,
    ThrowerIntrinsic.poison,fn,fn,fn,fn],()⟩

def slot (f : Fn) := if f.strict then thrower else f.id

def arguments (f : Fn) : Object :=
  ArgumentScripts.withMethods f.strict (Arguments.visible root []) (slot f) 9

def enter (h : Store) (f : Fn) := h.allocate (arguments f)

def caller := key "caller"

theorem installed (f : Fn) :
    base.node f.id = some fn ∧ base.node thrower = some ThrowerIntrinsic.poison ∧
    (arguments f).own caller = none ∧
    (arguments f).own calleeKey = some (ArgumentScripts.calleeDescriptor f.strict (slot f)) := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem root_clear : PrototypeGlobals.objectPrototype.own caller = none := by rfl'

theorem fresh (h : Store) (f : Fn) :
    let a := enter h f
    h.node a.1 = none ∧ a.2.node a.1 = some (arguments f) ∧
    ∀ i o, h.node i = some o → a.2.node i = some o :=
  ⟨h.allocate_fresh _,h.node_allocate _,fun _ _ hit => Heap.allocate_preserves hit _⟩

def HasRead (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  Get call h i k (.object i) 4 (.normal v,h)

def undefOrNull (miss : Bool) : V :=
  if miss then .undef else .primitive .null

end JsProof.Test262.ArgumentCallee
