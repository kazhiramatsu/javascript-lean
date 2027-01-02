import FlowClassStringBuildObserve

/-! Bindings and method observations use the same store as calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBuild.BuildFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open StringScripts (World State Argument)
open StringScripts.StringFlow (Code operand operand_effect arguments_effect bindName bind_effect
  readName harness plain plain_models)
open PrimitiveHome (key)

def command : Statement → Code Unit
  | .bind name writable x => bindName name writable x
  | .capture _ name => fetch (method name) fun _ => .done ()
  | .typeOf name want => fetch (method name) fun _ =>
    expectTrue (decide (want = Assignments.ascii "function"))
  | .read name d => .read fun h =>
    match h.extra.read name with
    | some (.primitive v) => expectTrue (Harness.same v d)
    | _ => .blocked "unreadable primitive"
  | .invoke app want => (call app).bind fun out => assertResult out.result want

theorem command_effect (s h) :
    effect (command s) h = (step h s).map receipt := by
  cases s with
  | bind => exact bind_effect ..
  | capture id name =>
    rw [command,step]
    cases method name <;> rfl
  | typeOf name want =>
    rw [command,step]
    apply Flow.Linear.Gate.found
    intro _
    by_cases hit : want = Assignments.ascii "function"
    · rw [decide_eq_true hit,ite_eq_left hit]
      rfl
    rw [decide_eq_false hit,ite_eq_right hit]
    rfl
  | read name d =>
    rw [command,effect,step]
    cases h.extra.read name with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      exact (Confirms.test _ _).again
  | invoke app want =>
    rw [command,step,sequence,call_effect]
    cases app.run h
    · rfl
    · rename_i out; exact (assert_effect out want).again

theorem step_iff {h s t} : step h s = some t ↔ Step h s t := by
  refine ⟨step_sound,?_⟩
  intro seen
  cases seen with
  | bind eq => exact eq
  | capture hit _ => rw [step,hit]; rfl
  | typeOf hit _ => rw [step,hit]; rfl
  | @read _ d read =>
    rw [step,read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left ((Harness.same_iff d d).mpr rfl)]
    rfl
  | invoke called seen =>
    rw [step,applied_iff.mpr called]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left (observed_iff.mpr seen)]
    rfl

theorem command_iff {s h t} : Flow.Runs machine (command s) h () t ↔ Step h s t :=
  (Flow.Linear.Commands.exact_run (command_effect s h)).trans step_iff

end JsProof.Test262.StringBuild.BuildFlow
