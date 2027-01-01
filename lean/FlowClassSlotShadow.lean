import FlowClassSlotEval
import FlowClassApplyScript

/-! Install the root property before creating the arguments object.
    The constructor performs direct own-slot installation and the resulting
    store, including the allocated callee, feeds subsequent observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentContexts.ContextFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open ArgumentScripts.MapFlow (Code)

open ArgumentScripts.MapFlow (visible visible_effect install install_effect inputs inputs_effect
  hoist hoist_effect)
open Descriptors.ApplyFlow (block block_effect performDefinition definition_effect)

def allocate (strict : Bool) (x : String) (vs : List V) : Code Unit :=
  (ArgumentScripts.MapFlow.visible vs).bind fun obj =>
  (emit fun s : Store => s.allocate obj).bind fun i =>
  (install strict i).bind fun _ =>
  .read fun t => .write (bindName t x (.object i)) (.done ())

theorem allocate_effect (strict x vs h) :
    effect (allocate strict x vs) h = some ((),ArgumentContexts.capture strict x vs h) := by
  rw [allocate,sequence,visible_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,install_effect]
  rfl

def mutate (p : RootCase) :=
  performDefinition false (.object root) (.primitive (.text p.name)) p.attributes

theorem mutate_effect (p h) : effect (mutate p) h = (p.mutate h).map receipt :=
  definition_effect ..

def shadow (strict : Bool) (p : RootCase) : Code Unit :=
  insist (p.safe strict) <|
  (hoist p.bindings).bind fun _ =>
  (block strict true p.bindings).bind fun _ =>
  (mutate p).bind fun _ =>
  (inputs p.values).bind fun vs =>
  insist (decide (vs.length ≤ Arrays.maxLength)) <|
  (allocate strict p.result vs).bind fun _ =>
  block strict true p.observations

theorem shadow_effect (strict p) :
    effect (shadow strict p) fresh = (p.run strict).map receipt := by
  rw [shadow,RootCase.run]
  apply Flow.Linear.Gate.allow
  intro _
  apply Flow.Linear.Framed.then_value (hoist_effect ..)
  apply Flow.Linear.Framed.then_heap (block_effect ..)
  intro base
  apply Flow.Linear.Framed.then_heap (mutate_effect ..)
  intro h
  apply Flow.Linear.Gate.after (inputs_effect ..)
  intro vs
  apply Flow.Linear.Gate.allow
  intro _
  apply Flow.Linear.Framed.then_value (allocate_effect ..)
  exact block_effect ..

theorem shadow_iff {strict p t} :
    Runs machine (shadow strict p) fresh () t ↔ Executed strict p t :=
  (Flow.Linear.Commands.exact_run (shadow_effect ..)).trans run_iff

theorem own_length {strict x vs h t} (got : Runs machine (allocate strict x vs) h () t) :
    (∀ j o, h.node j = some o → t.node j = some o) ∧
    ∃ a, t.node h.nodes.length = some a ∧
      a.own Assign.lengthKey = some (Arguments.size vs.length) := by
  rw [Flow.Linear.runs_iff,allocate_effect] at got
  cases got
  exact ⟨fun _ _ old => creation_frame old strict x vs,shadow_length ..⟩

end JsProof.Test262.ArgumentContexts.ContextFlow
