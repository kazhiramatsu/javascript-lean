import FlowClassValuePrepare

/-! Run the checks after class evaluation. Resolve metadata after
    the optional method call, preserving any super writes for all
    later checks. Absent metadata means compare the field itself. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)

def operand (q : Query) (id : ObjectId) : Code V :=
  if q.call then call id q.field else read id q.field

theorem operand_effect (q id s) :
    effect (operand q id) s = q.first s id := by
  rw [operand,Query.first]
  cases q.call with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),read_effect]
    cases ObjectBox.read s.heap id (key q.field) <;> rfl
  | true =>
    rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),call_effect]

def metadata (v : V) : Option String → Code V
  | none => .done v
  | some name =>
    match v with
    | .object id => read id name
    | _ => .blocked "expected function metadata"

theorem metadata_effect (v name s) :
    effect (metadata v name) s = (project s v name).map fun w => (w,s) := by
  cases name with
  | none => rfl
  | some name =>
    cases v with
    | object id => exact read_effect id name s
    | _ => rfl

def query (q : Query) (want : Expected) : Code Unit :=
  .read fun s =>
  fetch (s.receiver q.stat) fun id =>
  (operand q id).bind fun v =>
  (metadata v q.metadata).bind fun w =>
  .read fun t =>
    insist (decide (want.eval t = some w)) (.done ())

theorem query_effect (q want s) :
    effect (query q want) s = (q.run s want).map receipt := by
  rw [query,effect,Query.run]
  cases s.receiver q.stat with
  | none => rfl
  | some id =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,operand_effect]
    cases q.first s id with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,metadata_effect]
      cases project t v q.metadata with
      | none => rfl
      | some w =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
        cases decide (want.eval t = some w) <;> rfl

def command : Command → Code Unit
  | .call stat name =>
    .read fun s =>
    fetch (s.receiver stat) fun id =>
    (call id name).bind fun _ => .done ()
  | .same q want => query q want

theorem command_effect (cmd s) :
    effect (command cmd) s = (step s cmd).map receipt := by
  cases cmd with
  | same => exact query_effect ..
  | call stat name =>
    rw [command,effect,step]
    cases s.receiver stat with
    | none => rfl
    | some id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,call_effect]
      cases ClassFieldValue.call s id name <;> rfl

theorem commands (cmds s) :
    effect (Flow.Series.compile command cmds) s = (runAll s cmds).map receipt :=
  Flow.Linear.Commands.series command_effect (fun _ => rfl) (fun _ _ _ => rfl) s cmds

theorem commands_iff {s t cmds} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command cmds) s)
      (Flow.VM.start (.done ()) t) ↔ ClassFieldValue.Runs s cmds t :=
  (Flow.Linear.Commands.trace (commands cmds s)).trans ClassFieldValue.runAll_iff

end JsProof.Test262.ClassFieldValue.ValueFlow
