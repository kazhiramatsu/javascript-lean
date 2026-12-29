import Test262Uint8FactoryCall

/-!
The two calls use the same actual function property. Their receivers differ, but their newly allocated results both inherit the intrinsic prototype, with distinct fresh backing identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Factory
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method key)

structure Program where
  m : Format
  direct : Text
  viaSubclass : Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Finished (p : Program) (xs ys : List Nat) : Prop where
  law : Constructors.Binds MethodExtensions.edition26 p.m.method.path.names p.m.method.entry
  alias : ∀ call, Get call (start p.m) 0 (key p.m.method.key) (.object 0) 1
    (.normal (.object 2),start p.m)
  first : Factory p.m p.direct (.fresh xs)
  firstCall : dispatch p.m .undef p.direct (start p.m) =
    some (.normal (.object 3),left p.m xs)
  firstCheck : ∀ call, Get call (left p.m xs) 0 (key "prototype") (.object 0) 1
    (.normal (.object 1),left p.m xs)
  firstPrototype : prototype (left p.m xs) 3 = some 1
  declaration : prototype (derived p.m xs) 5 = some 0 ∧ prototype (derived p.m xs) 6 = some 1
  subclass : ∀ call, Get call (derived p.m xs) 5 (key p.m.method.key) (.object 5) 2
    (.normal (.object 2),derived p.m xs)
  second : Factory p.m p.viaSubclass (.fresh ys)
  secondCall : dispatch p.m (.object 5) p.viaSubclass (derived p.m xs) =
    some (.normal (.object 7),finalHeap p.m xs ys)
  secondCheck : ∀ call, Get call (finalHeap p.m xs ys) 0 (key "prototype") (.object 0) 1
    (.normal (.object 1),finalHeap p.m xs ys)
  secondPrototype : prototype (finalHeap p.m xs ys) 7 = some 1
  images : (finalHeap p.m xs ys).extra.images = [⟨3,4,xs⟩,⟨7,8,ys⟩]
  skipped : (finalHeap p.m xs ys).extra.constructed = 0

def Runs (p : Program) := ∃ xs ys, Finished p xs ys

def normal : Option Output → Bool
  | some (.fresh _) => true
  | _ => false

theorem normal_iff : normal (invoke m r s) = true ↔ ∃ xs, Factory m s (.fresh xs) := by
  constructor
  · intro ok
    cases h : invoke m r s with
    | none => rw [h] at ok; cases ok
    | some out =>
      rw [h] at ok
      cases out with
      | fresh xs => exact ⟨xs,invoke_iff.mp h⟩
      | _ => cases ok
  · rintro ⟨xs,hit⟩
    rw [invoke_iff.mpr hit]
    rfl

def approved (p : Program) :=
  normal (invoke p.m .undef p.direct) && normal (invoke p.m (.object 5) p.viaSubclass)

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,normal_iff,normal_iff]
  constructor
  · rintro ⟨⟨xs,first⟩,⟨ys,second⟩⟩
    let unused : Calls Memory := fun _ _ _ h => (.typeError,h)
    have layers := split p.m xs unused
    have checks := tested p.m xs ys unused
    have memory := distinct p.m xs ys
    exact ⟨xs,ys,Uint8Guard.bound _,binding _,first,allocate first _ _,
      fun call => (tested _ _ ys call).1,checks.2.2.1,⟨layers.1,layers.2.1⟩,inherited _ _,
      second,allocate second _ _,fun call => (tested _ _ _ call).2.1,checks.2.2.2.1,
      memory.1,memory.2.1⟩
  · rintro ⟨xs,ys,ok⟩
    exact ⟨⟨_,ok.first⟩,⟨_,ok.second⟩⟩

theorem Finished.equal_inputs (ok : Finished p xs ys) (same : p.direct = p.viaSubclass) :
    xs = ys := by
  have left := (invoke_iff (receiver := .undef)).mpr ok.first
  rw [same,invoke_iff.mpr ok.second] at left
  cases left
  rfl

end JsProof.Test262.Uint8Factory
