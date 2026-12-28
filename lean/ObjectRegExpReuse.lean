import ObjectRegExpDispatchLaws

/-! Exact identity condition for §22.2.4.1 step 2.
This equivalence permits effectful @@match and constructor getters.
It says which heap is returned and rules out any copy path. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDispatch
open RegExpConstructor (Ops)
open SpeciesConstructor (ctorKey)
variable {S : Type} {ops : Ops S} {slots : Slots} {m : Mode} {i j : ObjectId} {h u : Heap S}

theorem finish_never_reuses :
    ¬ Finished ops slots i rx f p h (.normal (.reuse j),u) := by
  intro ok
  unfold Finished at ok
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_,_,eq⟩ := ok;cases eq
  split at ok
  · cases ok with
    | normal _ eq => cases eq
  · cases ok

theorem copy_never_reuses :
    ¬ Copied ops slots i rx f h (.normal (.reuse j),u) := by
  intro ok
  cases ok with
  | normal _ done => exact finish_never_reuses done

theorem reuse_iff :
    Ran ops slots m h i f (.normal (.reuse j),u) ↔
      m = .call ∧ f = .undef ∧ i = j ∧ ∃ t,
        ops.strings.isRegExp h (.object i) = some (.normal true,t) ∧
        Get ops.getter t i ctorKey (.object i) ops.fuel (.normal (.object ops.ctor),u) := by
  constructor
  · intro ok
    cases ok with
    | normal first gate =>
      unfold Gated at gate
      split at gate
      next test =>
        obtain ⟨call,yes,omitted⟩ := test
        cases gate with
        | normal found choose =>
          unfold Chosen at choose
          split at choose
          next same =>
            cases same
            cases choose
            cases yes
            exact ⟨call,omitted,rfl,_,first,found⟩
          next => exact False.elim (copy_never_reuses choose)
      next => exact False.elim (copy_never_reuses gate)
  · rintro ⟨rfl,rfl,rfl,_,yes,found⟩
    exact identity yes found slots

theorem no_constructor_reuse :
    ¬ Ran ops slots .construct h i f (.normal (.reuse j),u) := by
  intro ok
  cases (reuse_iff.mp ok).1

theorem reuse_result
    (ok : Ran ops slots m h i f (.normal (.reuse j),u)) (other : Slots) :
    i = j ∧ Ran ops other m h i f (.normal (.reuse j),u) :=
  ⟨(reuse_iff.mp ok).2.2.1,reuse_iff.mpr (reuse_iff.mp ok)⟩

end JsProof.Objects.RegExpDispatch
