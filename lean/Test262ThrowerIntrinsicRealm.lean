import Test262PrototypeGuards
import Test262ThrowTypeRealm
import Test262ProxyCreateTerms
import Test262ProxyCreateInspect

/-! ECMA-262 2025 §§10.2.4.1, 10.2.11 and 10.4.4.6.
The slot used as the inherited poison accessor is now observable.
Supply its own non-configurable metadata and close the object. A
strict or non-simple call creates unmapped arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ThrowerIntrinsic
open Objects
open DescriptorScripts (V)
open PrototypeGlobals (World root parent thrower key invoke)
open PrototypeGuards (Metadata Fixed)
open ThrowType (Side)

def poison : Object :=
  {prototype := some parent, extensible := false,
   properties := [(key "length",.data Metadata.length.value false false false),
     (key "name",.data Metadata.name.value false false false)]}

def realm := PrototypeGlobals.initial.setNode thrower poison

def callee (strict simple : Bool) (side : Side) : Option ObjectId := do
  guard (strict || !simple)
  let args := ArgumentScripts.withMethods true (Arguments.visible root []) thrower realm.nodes.length
  ThrowType.accessor side (← args.own ArgumentScripts.calleeKey)

theorem unmapped {strict simple : Bool} (correct : (strict || !simple) = true) (side : Side) :
    callee strict simple side = some thrower := by
  unfold callee
  refine DescriptorScripts.guard_then.mpr ⟨correct,?_⟩
  dsimp only
  rw [ArgumentScripts.own_callee]
  cases side <;> rfl

theorem same_identity (side : Side) (strict : Bool) :
    callee strict false side = ThrowType.calleeGetter thrower := by
  rw [ThrowType.callee_getter]
  exact unmapped (by cases strict <;> rfl) side

theorem mapped_rejected (side : Side) : callee false true side = none := rfl

def call (id : ObjectId) (_ : V) (_ : List V) : Option (Outcome PrototypeGlobals.State V) := do
  guard (id == thrower)
  return (.typeError,realm)

theorem called (self : V) (args : List V) : call thrower self args = some (.typeError,realm) := rfl

theorem present : realm.node thrower = some poison := rfl

theorem frozen : Integrity.run Integrity.ordinary realm thrower (.check .frozen) =
    some (.normal true,realm) := Integrity.run_check present .frozen

theorem prototype : Lineage.reflectGet realm (.object thrower) =
    some (.normal (.object parent),realm) := rfl

theorem no_own (r : BoundProperties.Restricted) : poison.own r.key = none := by cases r <;> rfl

theorem slot (m : Metadata) : Fixed realm thrower m.key m.value := by
  cases m <;> exact ⟨poison,rfl,rfl⟩

def Probed (m : Metadata) :=
  Fixed realm thrower m.key m.value ∧
    ¬ Properties.Enumerates realm thrower m.key ∧
    Properties.WriteProbe invoke realm thrower m.key m.value m.trial false realm ∧
    PrototypeGuards.Refuses realm thrower m.key

theorem probed (m : Metadata) : Probed m := by
  refine ⟨slot m,PrototypeGuards.hidden (slot m),
    PrototypeGuards.read_only (slot m) invoke _ ?_,PrototypeGuards.refuses (slot m)⟩
  cases m <;> decide +kernel

end JsProof.Test262.ThrowerIntrinsic
