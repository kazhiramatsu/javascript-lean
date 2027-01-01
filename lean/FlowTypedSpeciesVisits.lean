import FlowTypedCallbackInit
import Test262TypedSpecies

/-! Quantify over host features, both endiannesses, every factory and
the constructor roster in the specified order. Each invocation receives
the same initialized bytes as its reference judgement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}

inductive Factories (a : TypedSpecies.Input) (body : Claim) (half le : Bool) : List Factory → Prop where
  | nil : Factories a body half le []
  | next {f : Factory} {fs : List Factory} :
      Visits (fun k => ∃ mem, TypedFill.Initialized a.sample k f le mem ∧ body k f le mem)
        (a.family.elements half) →
      Factories a body half le fs → Factories a body half le (f::fs)

def Complete (a : TypedSpecies.Input) (body : Claim) (direct : Bool) : Prop :=
  ∀ (flags : Features), (direct = false → flags.immutable = false) →
    ∀ half le, Factories a body half le (if direct then flags.direct else flags.factories)

variable {body old : Claim}

theorem factories_iff {fs : List Factory} {half : Bool}
    (same : ∀ k f le mem, Prepared a.sample k f le mem → (body k f le mem ↔ old k f le mem)) :
    Factories a body half le fs ↔ TypedSpecies.Factories a old half le fs := by
  constructor
  · intro runs
    induction runs with
    | nil => exact .nil
    | next hit _ ih =>
      refine .next (visits_iff.mpr ?_) ih
      intro k member
      obtain ⟨bytes,built,ran⟩ := visits_iff.mp hit k member
      have ok := TypedFill.initialized_iff.mp built
      exact ⟨bytes,ok,(same _ _ _ _ ok).mp ran⟩
  · intro runs
    induction runs with
    | nil => exact .nil
    | next hit _ ih =>
      refine .next (visits_iff.mpr ?_) ih
      intro k member
      obtain ⟨bytes,ok,ran⟩ := visits_iff.mp hit k member
      exact ⟨bytes,TypedFill.initialized_iff.mpr ok,(same _ _ _ _ ok).mpr ran⟩

theorem complete_iff {direct : Bool}
    (same : ∀ k f le mem, Prepared a.sample k f le mem → (body k f le mem ↔ old k f le mem)) :
    Complete a body direct ↔ TypedSpecies.Complete a old direct :=
  ⟨fun all flags mode half little => (factories_iff same).mp (all flags mode half little),
    fun all flags mode half little => (factories_iff same).mpr (all flags mode half little)⟩

end JsProof.Test262.TypedSpeciesComposition
