import FlowTypedProjectionInstance
import Test262TypedRABZero

/-! Check the prototype of the selected constructor, including the
alternate intrinsic used when the element kind changes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedProjectionComposition (inspect walk_effect)
open Flow.OrdinaryAccess (get get_iff)
open TypedRABZero.Choice (instanceOps)
open GeneratorMeta (key)

def test (c : Choice) : Code Memory (Objects.Completion Bool) :=
  .read fun s =>
    (get fire c.ctor (key "prototype") (.object c.ctor) s.nodes.length).bind (inspect resultId)

theorem instance_eq (c : Choice) (s : Memory) :
    effect (test c) s =
    Objects.HasInstance.run instanceOps s (.object c.ctor) (.object resultId) := by
  rw [test,effect,Flow.Linear.sequence,Flow.Linear.effect_of_implements
    (get_iff dispatches _ _ _ _)]
  have route : Objects.HasInstance.route instanceOps s (.object c.ctor) (.object resultId) =
      .inspect c.ctor resultId := by cases c <;> rfl
  rw [Objects.HasInstance.run,route]
  change (Objects.get TypedSpecies.call s c.ctor (key "prototype") (.object c.ctor)
    s.nodes.length >>= _) = _ >>= Objects.HasInstance.next instanceOps resultId
  apply Flow.Linear.continue_eq
  rintro ⟨status,t⟩
  cases status with
  | normal v =>
    cases v with
    | object parent => exact walk_effect resultId parent t
    | _ => rfl
  | _ => rfl

theorem instance_iff : Trace (test c) c.after (.normal true) c.after ↔
    Objects.HasInstance.ResultOf instanceOps c.after (.object c.ctor) (.object resultId)
      (.normal true,c.after) := by
  rw [Trace,Flow.Linear.trace_iff,instance_eq,Objects.HasInstance.run_iff]

end JsProof.Test262.ResizeZero
