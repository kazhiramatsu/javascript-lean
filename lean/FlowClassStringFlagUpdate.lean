import FlowClassRegExpFlagDefine
import Test262StringFlags

/-! Invert successful descriptor conversion and the ordinary definition
    to recover the complete modified realm, including the getter registry.
    Method assignment uses Set with the actual receiver instead. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (World State Expected)
open StringScripts.StringFlow (Code V)
open Strings.Protocol (Input)

theorem define_plan_iff {r i k a t} :
    Flow.Runs machine (definePlan i k a) r () t ↔ Defined r i k a t := by
  rw [Flow.Linear.Commands.exact_run (define_effect _ _ _ _)]
  refine ⟨defined,?_⟩
  rintro ⟨scope,d,u,before,after,desc,_,old,put,_,updated,_⟩
  have applied := (Objects.Properties.applyOne_iff (m := .object)).mpr
    (Objects.Properties.Applies.write old put)
  rw [define]
  dsimp only
  rw [Objects.Properties.defineProperty,desc]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Outcome.bind]
  rw [applied]
  dsimp only [Option.bind_some,Objects.Properties.Method.result]
  rw [ite_eq_left rfl]
  obtain ⟨h,s⟩ := t
  dsimp only at updated scope
  rw [← updated,← scope]
  dsimp only
  rw [ite_eq_left rfl]
  rfl

def throwingPlan : Code ObjectId :=
  (StringScripts.StringFlow.allocate {}).bind fun i => .read fun t =>
    .write {t with extra.bodies := (i,⟨none,.raise⟩) :: t.extra.bodies} (.done i)

theorem throwing_effect (h) :
    effect throwingPlan h = some (h.nodes.length,throwing h) := rfl

def assignThrow (r : Realm) (i : ObjectId) (k : Key) : Code Unit :=
  throwingPlan.bind fun fn =>
    (Flow.OrdinaryAccess.set (handler r.scope) i k (.object fn) (.object i) 3).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed method assignment"

theorem assigned_iff {r i k t} :
    Flow.Runs machine (assignThrow r i k) r.heap () t ↔
      Objects.Set (getter r.scope) (throwing r.heap) i k
        (.object r.heap.nodes.length) (.object i) 3 (.normal true,t) := by
  rw [assignThrow,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    rw [Flow.Linear.runs_iff,throwing_effect] at first
    cases first
    obtain ⟨out,_,update,done⟩ := Flow.Runs.bind_iff.mp rest
    rcases out with (_|_)|_|_ <;> cases done
    exact Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff (handles r.scope) ..).mp update)
  intro yes
  exact ⟨_,_,Flow.Linear.runs_iff.mpr (throwing_effect _),
    Flow.Runs.bind_iff.mpr ⟨_,_,(Flow.OrdinaryAccess.set_iff (handles r.scope) ..).mpr
      (Objects.set_iff.mp yes),.done⟩⟩

end JsProof.Test262.StringFlags.FlagFlow
