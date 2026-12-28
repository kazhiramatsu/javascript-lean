import ObjectSpeciesConstructor

/-! ECMA-262 (2025) §7.3.22, preserving effects from both property
accesses. Null has distinct consequences at the two positions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SpeciesConstructor
variable {S : Type} {ops : Ops S} {h t u : Heap S} {i j : ObjectId}

theorem absent_default
    (first : Get ops.getter h i ctorKey (.object i) ops.fuel (.normal .undef,t)) :
    Selected ops h i (.normal ops.intrinsic,t) := .normal first .absent

theorem null_rejected
    (first : Get ops.getter h i ctorKey (.object i) ops.fuel (.normal (.primitive .null),t)) :
    Selected ops h i (.typeError,t) := .normal first (.badPrimitive (by intro no;cases no))

theorem species_default
    (first : Get ops.getter h i ctorKey (.object i) ops.fuel (.normal (.object j),t))
    (second : Get ops.getter t j (.symbol ops.species) (.object j) ops.fuel (.normal v,u))
    (nullish : v = .undef ∨ v = .primitive .null) :
    Selected ops h i (.normal ops.intrinsic,u) := by
  rcases nullish with rfl|rfl <;> exact .normal first (.property (.normal second rfl))

theorem species_rejected
    (first : Get ops.getter h i ctorKey (.object i) ops.fuel (.normal (.object j),t))
    (second : Get ops.getter t j (.symbol ops.species) (.object j) ops.fuel (.normal (.object k),u))
    (no : ops.constructible u k = false) :
    Selected ops h i (.typeError,u) := by
  refine .normal first (.property (.normal second ?_))
  rw [finish,no];rfl

end JsProof.Objects.SpeciesConstructor
