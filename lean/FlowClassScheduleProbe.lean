import FlowClassScheduleConstruct
import FlowClassDataProbe

/-! Direct and borrowed hasOwnProperty have different lookup checks.
    Destructive verification changes the heap visible to subsequent
    declarations and constructions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSchedule.ScheduleFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

def probe (p : Probe) : Code Unit :=
  .read fun h =>
  fetch (ClassSchedule.lookup h p.target) fun id =>
  fetch p.wanted.datum fun d =>
  let old := Objects.Value.primitive d
  fetch (Classes.Fields.trial (some p.wanted) old) fun sample =>
    Flow.DataProbe.check id p.name old sample

theorem probe_effect (p h) :
    effect (probe p) h = (p.run h).map receipt := by
  rw [probe,effect,Probe.run]
  cases ClassSchedule.lookup h p.target with
  | none => rfl
  | some id =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases p.wanted.datum with
    | none => rfl
    | some d =>
      dsimp only [Option.bind_some]
      cases Classes.Fields.trial (some p.wanted) (.primitive d) with
      | none => rfl
      | some sample => exact Flow.DataProbe.check_effect ..

theorem probe_iff {p h t} :
    Flow.Runs machine (probe p) h () t ↔ Probed p h t :=
  (Flow.Linear.Commands.exact_run (probe_effect p h)).trans ClassSchedule.probe_iff

def present (id : ObjectId) (name : Values.Text) : Code Bool :=
  .read fun h => fetch (h.node id) fun obj => .done (obj.own (.string name)).isSome

def own (borrowed : Bool) (owner : String) (name : Values.Text) : Code Bool :=
  .read fun h =>
  fetch (ClassSchedule.lookup h owner) fun id =>
    if !borrowed then
      (Flow.OrdinaryAccess.lookup id (key "hasOwnProperty") h.nodes.length).bind fun
        | none => present id name
        | some _ => .blocked "shadowed hasOwnProperty"
    else present id name

theorem own_effect (borrowed owner name h) :
    effect (own borrowed owner name) h =
      (ClassSchedule.own h borrowed owner name).map fun b => (b,h) := by
  rw [own,effect,ClassSchedule.own]
  cases ClassSchedule.lookup h owner with
  | none => rfl
  | some id =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases borrowed
    · rw [Bool.not_false,ite_eq_left rfl,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
      cases search h id (key "hasOwnProperty") h.nodes.length with
      | none => rfl
      | some hit =>
        cases hit with
        | none =>
          dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,present,effect]
          cases h.node id <;> rfl
        | some _ => rfl
    · rw [ite_eq_right (by decide : (!true) ≠ true),present,effect]
      cases h.node id <;> rfl

end JsProof.Test262.ClassSchedule.ScheduleFlow
