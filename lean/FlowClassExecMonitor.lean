import FlowClassExecActuals

/-! Observe the captured arguments, not an expected stand-in array.
    The count is a separate read from the final local environment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecArguments.CallFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff table models installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open StringScripts (World State)
open StringScripts.StringFlow (V Code allocate tick tick_effect basic basic_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {v : V} {b : Slots}
  {p : Program} {phase : Phase} {pad : Padding}

def fields (s : Text) (b : Slots) (x : Row) : Code Unit := .read fun h =>
  match h.extra.read b.args with
  | some (.object i) =>
    (sample i Assign.lengthKey x.length).bind fun _ =>
      sample i RegExpExec.zeroKey (.text (x.entry.getD s))
  | _ => .blocked "missing captured arguments"

def Actuals (s : Text) (b : Slots) (x : Row) (h : World) :=
  ∃ i, h.extra.read b.args = some (.object i) ∧
    Saw h i Assign.lengthKey x.length ∧ Saw h i RegExpExec.zeroKey (.text (x.entry.getD s))

theorem fields_iff :
    Runs machine (fields s b x) h () t ↔ Actuals s b x h ∧ t = h := by
  rw [fields,Runs.read_iff]
  constructor
  · intro hit
    cases input : h.extra.read b.args with
    | none => rw [input] at hit;cases hit
    | some val =>
      rw [input] at hit
      cases val with
      | primitive | symbol => cases hit
      | object i =>
        obtain ⟨_,_,first,next⟩ := Runs.bind_iff.mp hit
        obtain ⟨len,rfl⟩ := (sample_effect ..).run.mp first
        obtain ⟨zero,rfl⟩ := (sample_effect ..).run.mp next
        exact ⟨⟨i,input,saw_iff.mp len,saw_iff.mp zero⟩,rfl⟩
  rintro ⟨⟨i,input,len,zero⟩,rfl⟩
  rw [input]
  exact .bind ((sample_effect ..).run.mpr ⟨saw_iff.mpr len,rfl⟩)
    ((sample_effect ..).run.mpr ⟨saw_iff.mpr zero,rfl⟩)

theorem counted_iff {name want} : counted h name want = true ↔
    ∃ d, h.extra.read name = some (.primitive d) ∧ Harness.same d want = true := by
  constructor
  · unfold counted
    rcases hit : h.extra.read name with _ | (_|_|_) <;> try solve | intro bad;cases bad
    intro ok
    exact ⟨_,rfl,ok⟩
  rintro ⟨d,hit,eq⟩
  rw [counted,hit];exact eq

end JsProof.Test262.RegExpExecArguments.CallFlow
