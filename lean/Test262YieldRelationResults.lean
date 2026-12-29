import Test262Reflexivity
import Test262YieldRelationTrace

/-!
Three next calls with arbitrary arguments on two membership
assignments. The strictness distinction is preserved through the local
Boolean generator. The observable distinction is which iterator's
completion supplies the value assigned after each yield.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

def pair (strict star : Bool) (x y z : V) : Option (List Observation × List (List V)) := do
  let s ← initial strict star [⟨star,.hit⟩,⟨star,.miss⟩]
  let (a,t) ← inspect s x
  let (b,u) ← inspect t y
  let (c,v) ← inspect u z
  return ([a,b,c],v.store.forwards)

def results (x y : V) : List Observation :=
  [⟨flag false,flag true,.undef⟩,⟨flag false,flag false,x⟩,⟨flag true,.undef,y⟩]

private theorem literal : (fun (b : Bool) (x y z : V) => pair b false x y z) =
    (fun _ _ y z => some (results y z,[])) := by kernel_rfl

theorem basic (strict : Bool) (x y z : V) :
    pair strict false x y z = some (results y z,[]) := by
  exact congrFun (congrFun (congrFun (congrFun literal strict) x) y) z

private theorem boxed : pair false true =
    (fun _ y z => some (results .undef .undef,[[.undef,y],[.undef,z]])) := by kernel_rfl
private theorem primitive : pair true true =
    (fun _ y z => some (results .undef .undef,[[.undef,y],[.undef,z]])) := by kernel_rfl

theorem star (strict : Bool) (x y z : V) :
    pair strict true x y z = some (results .undef .undef,[[.undef,y],[.undef,z]]) := by
  cases strict with
  | false => rw [boxed]
  | true => rw [primitive]

theorem mode_irrelevant (delegates : Bool) (x y z : V) :
    pair false delegates x y z = pair true delegates x y z := by
  cases delegates with
  | false => rw [basic,basic]
  | true => rw [star,star]

end JsProof.Test262.YieldRelation
