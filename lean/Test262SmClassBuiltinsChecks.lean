import Test262SmClassBuiltinsFields

/-!
Resolve the real well-known symbol before applying OrdinaryHasInstance to each selected class and builtin. A sibling test fails. Separate the Array brand check from the ordinary prototype walk.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

def ops : HasInstance.Ops Unit where
  callable _ i := decide (i = 0 ∨ i = 10 ∨ i = 13 ∨ i = 15)
  target _ _ := none
  delegate _ _ _ := none
  prototype := TargetSuper.inherited
  walk := HasInstance.ordinaryWalk

def classified (h : Store) (n i : Nat) :=
  Get deny h n hasInstance (.object n) h.nodes.length (.normal (.object 4),h) ∧
  HasInstance.ResultOf ops h (.object n) (.object i) (.normal true,h)

def brands (j : Job) : Arrays.Brands Unit :=
  ⟨fun _ i => j.isArray && decide (i = 1 ∨ i = 11 ∨ i = 16 ∨ i = 17),fun _ _ => .ordinary⟩

structure Both (j : Job) (h : Store) (n i : Nat) : Prop where
  subclass : classified h n i
  base : classified h 0 i
  array : j.isArray = true → Arrays.Classifies (brands j) h (.object i) (.normal true)

theorem explicit_sub (l : Layout) : classified (marked l) 10 11 := by
  cases l <;> exact ⟨get_iff.mpr rfl,HasInstance.run_iff.mp rfl⟩

theorem explicit_base (l : Layout) : classified (marked l) 0 11 := by
  cases l <;> exact ⟨get_iff.mpr rfl,HasInstance.run_iff.mp rfl⟩

theorem default_sub (l : Layout) : classified (last l) 13 16 := by
  cases l <;> exact ⟨get_iff.mpr rfl,HasInstance.run_iff.mp rfl⟩

theorem default_base (l : Layout) : classified (last l) 0 16 := by
  cases l <;> exact ⟨get_iff.mpr rfl,HasInstance.run_iff.mp rfl⟩

theorem first_test (j : Job) : Both j (marked j.shape) 10 11 := by
  refine ⟨explicit_sub _,explicit_base _,?_⟩
  intro yes
  exact .array (o:={prototype:=some 9,properties:=[(key "called",.fresh (flag true))]}) rfl
    (Bool.and_eq_true_iff.mpr ⟨yes,rfl⟩)

theorem second_test (j : Job) : Both j (last j.shape) 13 16 := by
  refine ⟨default_sub _,default_base _,?_⟩
  intro yes
  exact .array (o:={prototype:=some 12}) rfl (Bool.and_eq_true_iff.mpr ⟨yes,rfl⟩)

theorem cross_rejected (l : Layout) :
    HasInstance.ResultOf ops (last l) (.object 15) (.object 16) (.normal false,last l) ∧
    HasInstance.ResultOf ops (last l) (.object 13) (.object 17) (.normal false,last l) := by
  cases l <;> exact ⟨HasInstance.run_iff.mp rfl,HasInstance.run_iff.mp rfl⟩

end JsProof.Test262.SmClassBuiltins
