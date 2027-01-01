import FlowClassKeyRun
import FlowClassProbeKey

/-! Check the absence of a given property on two other objects,
    then test the instance itself with the same live heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldKeys.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (World State put)
open SuperMethod.MethodFlow (Code)
open ClassProcess (Site)
open Flow.Linear.Commands (receipt)
open Values (Text)

def absent (obj : ObjectId) (key : Label) : Code Unit :=
  (property key).bind fun k =>
  .read fun h => fetch (h.node obj) fun o =>
    insist (decide (o.own k = none)) (.done ())

theorem absent_effect (id key h) :
    effect (absent id key) h = (missing h id key).map fun _ => receipt h := by
  rw [absent,sequence,property_effect,missing]
  cases key.resolve h with
  | none => rfl
  | some k =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
    cases h.node id with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases decide (o.own k = none) <;> rfl

def probe (s : Site) (p : Probe) : Code Unit :=
  (absent s.cls.prototype p.onPrototype).bind fun _ =>
  (absent s.cls.ctor p.onClass).bind fun _ =>
  (property p.onInstance).bind fun k =>
  fetch p.value.datum fun d =>
    let old := Objects.Value.primitive d
    fetch (Classes.Fields.trial (some p.value) old) fun sample =>
      Flow.DataProbe.examine s.obj k old sample

theorem probe_effect (s p h) :
    effect (probe s p) h = (p.run s h).map receipt := by
  rw [probe,sequence,absent_effect,Probe.run]
  cases missing h s.cls.prototype p.onPrototype with
  | none => rfl
  | some =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,receipt]
    rw [sequence,absent_effect]
    cases missing h s.cls.ctor p.onClass with
    | none => rfl
    | some =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,receipt]
      rw [sequence,property_effect]
      cases p.onInstance.resolve h with
      | none => rfl
      | some k =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        cases p.value.datum with
        | none => rfl
        | some d =>
          dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
          cases Classes.Fields.trial (some p.value) (.primitive d) with
          | none => rfl
          | some sample => exact Flow.DataProbe.examine_effect _ _ _ _ _

theorem probes (s ps h) :
    effect (Flow.Series.compile (probe s) ps) h = (checks s h ps).map receipt :=
  Flow.Linear.Commands.series (probe_effect s) (fun _ => rfl) (fun _ _ _ => rfl) h ps

end JsProof.Test262.ClassFieldKeys.KeyFlow
