import ObjectHasInstance
import Test262ErrorFamilyAllocation
import Test262ModuleImportReaction

/-!
Preserve the exact error object and message across rejection. A
pristine realm has the ordinary @@hasInstance method on Function.prototype.
Run OrdinaryHasInstance on the TypeError constructor, then perform the
inherited constructor read and the own message read on that same object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleImportFailure
open Objects Values
open GeneratorMeta (key)
open ErrorFamily (Family World)

def realm : World := {helpers := .plain}
def location := realm.heap.nodes.length
def address := Objects.Value.object location
def failed := Async.Outcome.rejected (.object location)

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

def ops : HasInstance.Ops Unit :=
  ⟨fun _ i => i == Family.typeError.ctor,fun _ _ => none,fun _ _ _ => none,
    fun h i => Objects.get inert h i (key "prototype") (.object i) 1,HasInstance.ordinaryWalk⟩

def raised (message : Text) := (realm.build Family.typeError.proto (.given message)).2.heap

structure ObservedError (message : Text) : Prop where
  fresh : realm.heap.node location = none
  allocated : realm.invoke "TypeError" true (.given message) =
    some (address,(realm.build Family.typeError.proto (.given message)).2)
  brand : HasInstance.ResultOf ops (raised message) (.object Family.typeError.ctor)
    address (.normal true,raised message)
  ctor : Get inert (raised message) location (key "constructor") address 2
    (.normal (.object Family.typeError.ctor),raised message)
  text : Get inert (raised message) location (key "message") address 1
    (.normal (.primitive (.text message)),raised message)

theorem observed_error (message : Text) : ObservedError message := by
  refine ⟨?_,ErrorFamily.direct_builtin .plain .typeError (.given message) true,
    HasInstance.run_iff.mp ?_,get_iff.mpr ?_,get_iff.mpr ?_⟩ <;> rfl

theorem instance_unique {message b t}
    (r : HasInstance.ResultOf ops (raised message) (.object Family.typeError.ctor)
      address (.normal b,t)) : b = true ∧ t = raised message := by
  have h := HasInstance.deterministic r (observed_error message).brand
  cases h
  exact ⟨rfl,rfl⟩

theorem message_unique {message v t}
    (read : Get inert (raised message) location (key "message") address 1 (.normal v,t)) :
    v = .primitive (.text message) ∧ t = raised message := by
  have h := (get_iff.mp read).symm.trans (get_iff.mp (observed_error message).text)
  cases h
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleImportFailure
