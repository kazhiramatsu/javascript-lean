import Test262FunctionMembershipBound

/-! Each delegate must repeat InstanceofOperator on its target. For these wrappers the next method comes from the unmodified function prototype, so delegation reaches the base constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def wrapper (i : ObjectId) (h : Store) :=
  Picked h i (key "bind") 14 ∧ Picked h i tag method

def Calls (a b c : Bool) := Constructed ∧
  Picked initial holder (key "x") localFn ∧ Picked created holder (key "x") localFn ∧
  wrapper localFn wrappers ∧ wrapper 16 wrappers ∧
  binding 16 = some ⟨localFn,.object holder,[]⟩ ∧
  binding 17 = some ⟨16,.object holder,[]⟩ ∧ binding 18 = some ⟨16,.object 17,[]⟩ ∧
  Returned (layers 2) wrappers (.object 16) (.object 15) a ∧
  Returned (layers 2) wrappers (.object 17) (.object 15) b ∧
  Returned (layers 2) wrappers (.object 18) (.object 15) c

theorem first_layer (x : V) :
    HasInstance.run (layers 1) wrappers (.object 16) x =
    HasInstance.run (layers 0) wrappers (.object localFn) x := by
  rw [binding_step (b:=⟨localFn,.object holder,[]⟩) rfl]
  apply FunctionHeritage.inherited (method:=method) (get_iff.mpr rfl) rfl

theorem two_layers {i self} (record : binding i = some ⟨16,self,[]⟩) (x : V) :
    HasInstance.run (layers 2) wrappers (.object i) x =
    HasInstance.run (layers 0) wrappers (.object localFn) x := by
  rw [binding_step record,← first_layer x]
  apply FunctionHeritage.inherited (method:=method) (get_iff.mpr rfl) rfl

theorem wrapped_calls : Calls true true true := by
  have out : HasInstance.run (layers 0) wrappers (.object localFn) (.object 15) =
      some (.normal true,wrappers) := by rfl'
  have yes {i self} (record : binding i = some ⟨16,self,[]⟩) :
      Returned (layers 2) wrappers (.object i) (.object 15) true :=
    ⟨_,HasInstance.run_iff.mp ((two_layers record _).trans out)⟩
  exact ⟨constructed,get_iff.mpr rfl,get_iff.mpr rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,rfl,rfl,rfl,
    ⟨wrappers,HasInstance.run_iff.mp (by rfl')⟩,
    yes (self:=.object holder) rfl,yes (self:=.object 17) rfl⟩

end JsProof.Test262.FunctionMembership
