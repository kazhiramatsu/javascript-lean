import Test262IntlLegacyPoison

/-!
OrdinaryHasInstance sees the namespace as a non-instance. Both
normative-optional settings therefore return the fresh formatter.
The throwing getter remains installed and unobserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacy
open Values Objects


open Intl.Legacy (Family)
open IntlConstruction (root ctor proto selected proper constructor)
open ConstructorRealm (instanceObject)
open GeneratorMeta (Store)

def localSymbol : SymbolId := 13
def nativeOps := ownOps localSymbol
def unbound (f : Family) := dirty f false
def callFresh (f : Family) (enabled : Bool) :=
  Intl.invoke f.service ctor none (.object root) [] (unbound f) fun target self _ h =>
    Outcome.after (Intl.construct (IntlConstruction.ops h) (fun _ => proto)
      f.service .omitted target h) fun id t => Intl.Legacy.chain nativeOps enabled none self id t

structure Fresh (f : Family) : Prop where
  installed : Shadow f false
  allowed : f.service.requiresNew = false
  made : IntlConstruction.Proper f.service .omitted (unbound f) createdId (make (unbound f))
  missing : HasInstance.ResultOf (membership poison) (make (unbound f)) (.object ctor)
    (.object root) (.normal false,make (unbound f))
  returned : ∀ enabled, callFresh f enabled =
    some (.normal (.object createdId),make (unbound f))
  intact : (make (unbound f)).node ctor = some (poisoned f)

theorem fresh (f : Family) : Fresh f := by
  have proper0 : IntlConstruction.Proper f.service .omitted (unbound f) createdId (make (unbound f)) :=
    proper (selected (by cases f <;> kernel_rfl)) (by cases f <;> kernel_rfl)
  have missing : HasInstance.ResultOf nativeOps.ordinary (make (unbound f)) (.object nativeOps.ctor)
      (.object root) (.normal false,make (unbound f)) := HasInstance.run_iff.mp (by cases f <;> rfl)
  refine ⟨shadow f false,by cases f <;> rfl,proper0,missing,?_,rfl⟩
  intro enabled
  have done := Intl.Legacy.unlinked (enabled:=enabled) (created:=createdId) missing
  cases f <;> exact done

end JsProof.Test262.IntlLegacy
