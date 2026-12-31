import Test262FunctionMembershipLoopsTally
import ObjectPrototypeChangeRules

/-! The constructor returns a nested function. Its legacy __proto__ assignment runs the inherited setter with the original receiver. This part requires the normative optional Object.prototype accessor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

open Prototypes (legacyKey)

def root : Object := {properties := [(legacyKey,.accessor (some 15) (some 16) false true)]}
def source : Store := (((FunctionMembership.initial.setNode 0 root).allocate fn).2.allocate fn).2
def setter : Objects.Calls Unit := fun id self args h =>
  match id,args with
  | 16,[v] => (Prototypes.Change.run 0 .legacy h self v).getD (.typeError,h)
  | _,_ => (.typeError,h)

def body : FunctionNew.Base.Body Unit := fun _ h => do
  let (b,t) := FunctionNew.ordinary h "b" 0
  let (.normal (.object p),g) ← readAt t localFn (key "prototype") | none
  let (.normal true,u) ← Objects.set setter g b legacyKey (.object p) (.object b) 4 | none
  return (.normal (.object b),u)

def provisional := (source.allocate {prototype := some 10}).2
def inner := (FunctionNew.ordinary provisional "b" 0).2
def bObject (p : Nat) := {FunctionNew.ordinaryFunction "b" 0 18 with prototype := some p}
def linked := inner.setNode 19 (bObject 10)

theorem nested :
    Picked inner localFn (key "prototype") 10 ∧
    Set setter inner 19 legacyKey (.object 10) (.object 19) 4 (.normal true,linked) ∧
    Prototypes.Change.Applied 0 .legacy inner (.object 19) (.object 10) (.normal .undef,linked) ∧
    FunctionNew.Base.Constructed FunctionSurface.call body 0 localFn 4 source
      (.normal (.object 19),linked) :=
  ⟨get_iff.mpr rfl,set_iff.mpr (by rfl'),Prototypes.Change.applied (by rfl'),
    FunctionNew.Base.construct_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionMembershipLoops
