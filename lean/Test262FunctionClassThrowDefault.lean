import ObjectConstructorStage
import Test262SmClassRejectCall

/-! Empty class bodies create built-in default constructors. The
NewTarget check is made in the constructor's realm, even when the
function reference was obtained from a different global object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)
open ConstructorStage (Event Returned determined before_pop)

def defaultEvents (origin : Origin) : List Event :=
  [.push origin,.reject .typeError,.pop]

structure DefaultCall (origin : Origin) (name : String) (e : Fault) : Prop where
  created : (SmClassReject.first name).node 5 = some (TargetSuper.constructor name 0 1 4)
  entered : SmClassReject.Called 5 (SmClassReject.first name)
  restored : Returned .caller (defaultEvents origin) e

theorem default_call (origin : Origin) (name : String) :
    DefaultCall origin name ⟨origin,.typeError⟩ :=
  ⟨rfl,SmClassReject.called ..,before_pop _ _ _⟩

theorem default_locality (ok : DefaultCall origin name e) :
    e = ⟨origin,.typeError⟩ := determined ok.restored (default_call origin name).restored

theorem default_foreign_not_local (name : String) (run : DefaultCall .other name e) :
    ¬ Catch e ⟨.caller,.typeError⟩ := by
  rw [default_locality run]
  exact wrong_realm (by intro eq;cases eq) _

end JsProof.Test262.FunctionClassThrow
