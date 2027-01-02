import JModelAssignInvoke

/-! Compare separate observations on the same state. Setup expressions,
including definitions and integrity changes, run on the same machine as
the calls and can affect all subsequent observations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Statement store step expected)
open Flow.Linear.Gate (allow found value)

def owner (h : Realm) (id : String) : Option (ObjectId × Objects.Object) := do
  let .object i ← h.load id | none
  return (i,← h.node i)

def command (cmp : Bool) : Statement → Code Unit
  | .invoke a use => invoke a use
  | .declare id x => .read fun h =>
    insist (h.load id).isNone <| (input x).bind fun v =>
      .read fun t => .write (store t id v) (.done ())
  | .effect x => (input x).bind fun _ => .done ()
  | .same seen want => .read fun h =>
    fetch (seen.eval h) fun actual =>
      .read fun t => fetch (expected t want) fun value =>
        insist (Test262.Properties.same actual value) (.done ())
  | .absent id k => .read fun h =>
    fetch (owner h id) fun (_,o) => insist (o.own (.string k)).isNone (.done ())
  | .startLog => .read fun h =>
    insist (cmp && h.extra.log.isNone) <|
      .write {h with extra := {h.extra with log := some []}} (.done ())
  | .compare wanted => .read fun h =>
    insist (cmp && decide (h.extra.log = some wanted)) (.done ())

theorem command_effect (cmp s h) : effect (command cmp s) h = (step cmp h s).map receipt := by
  cases s with
  | invoke => exact invoke_effect _ _ _ _
  | declare id x =>
    dsimp only [step,Test262.Assignments.simple,command,effect]
    apply allow
    intro _
    apply value (input_effect _ _)
    intros
    rfl
  | effect x =>
    dsimp only [step,Test262.Assignments.simple,command]
    rw [sequence,input_effect]
    cases x.eval h <;> rfl
  | same seen want =>
    dsimp only [step,Test262.Assignments.simple,command,effect]
    apply found
    intro actual
    rw [effect]
    apply found
    intro v
    apply allow
    intro _
    rfl
  | absent id k =>
    dsimp only [step,Test262.Assignments.simple,command,effect]
    apply found
    rintro ⟨i,o⟩
    apply allow
    intro _
    rfl
  | startLog | compare =>
    dsimp only [step,Test262.Assignments.simple,command,effect]
    apply allow
    intro _
    rfl

end JsProof.JSCert.Registered.AssignVM
