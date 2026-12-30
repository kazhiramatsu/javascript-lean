import Test262IntlReceiverCallsRealm
import ObjectDateCallNow

/-!
No observation in this fragment inspects the contents of a Date.
Model string parsing by any total time value function, including
invalid results. Preserve distinct identities and slots without
fixing a local time zone, DST policy or wall clock.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects


open Dates (World Epoch)
abbrev Inputs := Option (Text × Text)
abbrev Time := Text → Epoch

def readings (d : Inputs) (parseDate : Time) (now : Dates.CallNow.Reading) : Epoch × Epoch :=
  match d with
  | some (x,y) => (parseDate x,parseDate y)
  | none => (.finite now.milliseconds,.invalid)

def start (a : API) : World Unit := ⟨dateBase a,fun _ => none⟩
def pair (a : API) (x y : Epoch) :=
  ((start a).push dateObject (some x)).push dateObject (some y)
def world (a : API) (x y : Epoch) : World Unit :=
  ⟨scene a,(pair a x y).internal⟩

structure Times (a : API) (x y : Epoch) : Prop where
  nonalias : (15 : ObjectId) ≠ 16
  fresh : (dateBase a).node 15 = none
  kept : (start a).extendsHeap (pair a x y)
  first : (scene a).node 15 = some dateObject
  second : (scene a).node 16 = some dateObject
  left : (world a x y).slot (.object 15) = some (15,x)
  right : (world a x y).slot (.object 16) = some (16,y)

theorem times (a : API) (x y : Epoch) : Times a x y := by
  have one := (start a).pushed dateObject (some x)
  have two := ((start a).push dateObject (some x)).pushed dateObject (some y)
  exact ⟨by decide,by cases a <;> rfl,World.append one.2.2.2 two.2.2.2,
    by cases a <;> rfl,by cases a <;> rfl,by cases a <;> rfl,by cases a <;> rfl⟩
end JsProof.Test262.IntlReceiverCalls
