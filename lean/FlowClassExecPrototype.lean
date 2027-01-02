import FlowClassGeneratorLaunch
import FlowClassStringFlagUpdate

/-! Resolve the RegExp constructor before reading its prototype.
    Preserve possible effects of both lookups. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

def resolve : Code Unit :=
  (load globalId (key "RegExp")).bind fun
  | .object i =>
    (load i (key "prototype")).bind fun v =>
      expectTrue (decide (v = .object StringFlags.prototype))
  | _ => .blocked "missing RegExp constructor"

theorem resolve_iff : Runs machine resolve h () t ↔ Prototype h t := by
  rw [resolve,Runs.bind_iff]
  constructor
  · rintro ⟨v,w,root,rest⟩
    cases v with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨_,_,read,guarded⟩ := Runs.bind_iff.mp rest
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp guarded
      cases of_decide_eq_true eq
      exact ⟨i,w,reads.mp root,reads.mp read⟩
  rintro ⟨i,w,root,read⟩
  exact ⟨_,w,reads.mpr root,.bind (reads.mpr read)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

theorem prototype_iff : prototype h = some t ↔ Prototype h t := by
  refine ⟨prototype_read,?_⟩
  rintro ⟨i,w,root,read⟩
  rw [prototype,StringMutation.read_iff.mpr root]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [StringMutation.read_iff.mpr read]
  rfl

end JsProof.Test262.RegExpActions.ActionFlow
