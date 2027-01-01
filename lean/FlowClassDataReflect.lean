import FlowClassReflectOrdinary
import FlowClassApplyScript
import Test262ReflectData

/-! Ordinary targets and explicit receivers are validated in the heap after
    argument evaluation. This profile refuses object coercion paths. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
namespace JsProof.Test262.ReflectData.DataFlow
open Objects
open Objects.Reflection (Action Method)
open DescriptorScripts (State Store V)
open Descriptors.ApplyFlow (value value_effect)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code Store
abbrev Status := Objects.Completion V

def conversion : Flow.Coercion.Methods State Empty Empty where
  get _ _ := .blocked "object coercion is outside the data profile"
  callable _ _ := false
  call _ _ _ := .blocked "coercion call"

theorem converts : Flow.Coercion.Models machine conversion ops.conversion :=
  ⟨fun _ _ => Flow.Effect.Implements.blocked _,fun _ _ => rfl,
    fun _ _ _ => Flow.Effect.Implements.blocked _⟩

def performAction (i : ObjectId) (a : Action) : Code Status :=
  .read fun s => insist (permitted s i a)
    (Flow.Reflected.ordinary DescriptorScripts.root Descriptors.ApplyFlow.fire i a)

theorem action_effect (i a s) : effect (performAction i a) s = dispatch s i a := by
  rw [performAction,effect,dispatch]
  cases permitted s i a with
  | false => rfl
  | true =>
    exact effect_of_implements (Flow.Reflected.ordinary_iff Descriptors.ApplyFlow.dispatch ..) s

def methods : Flow.Reflected.Methods State Empty Empty :=
  ⟨conversion,Descriptors.ApplyFlow.fire,performAction⟩

theorem models : Flow.Reflected.Models machine methods ops := by
  refine ⟨converts,Descriptors.ApplyFlow.dispatch,?_⟩
  intro i a h out t
  rw [Flow.Linear.runs_iff]
  exact (congrArg (fun r => r = some (out,t)) (action_effect i a h)).to_iff

def call (m : Method) (target : V) (args : List V) : Code Status :=
  Flow.Reflected.run ops methods m target args

theorem call_effect (m target args h) :
    effect (call m target args) h = Reflection.run ops h m target args :=
  effect_of_implements (Flow.Reflected.run_iff models ..) h

theorem call_trace {m target args h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call m target args) h)
      (Flow.VM.start (.done out) t) ↔ Reflection.Executes ops h m target args (out,t) :=
  Flow.Reflected.trace _ models

end JsProof.Test262.ReflectData.DataFlow
