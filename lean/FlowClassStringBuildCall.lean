import FlowClassStringRecipeTrace
import FlowClassStringSeries
import Test262StringBuild

/-! Method resolution and explicit-this checks precede the operand list.
    Once the arguments are available the recipe can skip e.g. an unused
    fill string, but it cannot skip its argument expression. -/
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

def call (app : Application) : Code Report :=
  (operand app.receiver).bind fun x =>
    fetch (method app.name) fun m => .read fun t =>
      insist (app.explicitThis || StringScripts.direct t x) <|
        (Flow.Events.compile operand app.args).bind fun args =>
          Flow.TextRecipe.compile plain StringScripts.operations (m.recipe capacity x args)

theorem call_effect (app h) :
    effect (call app) h = (Application.run app h).map Flow.TextRecipe.pair := by
  rw [call,sequence,operand_effect,Application.run]
  cases StringScripts.evaluate app.receiver h with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases method app.name with
    | none => rfl
    | some m =>
      dsimp only [fetch,effect,Option.bind_some]
      cases app.explicitThis || StringScripts.direct t x
      · rfl
      rw [insist,ite_eq_left (rfl : true = true),ite_eq_left (rfl : true = true)]
      rw [sequence,arguments_effect]
      cases StringScripts.arguments app.args t with
      | none => rfl
      | some result =>
        obtain ⟨args,u⟩ := result
        exact Flow.TextRecipe.compile_effect plain_models (m.recipe capacity x args) u

theorem applied_iff {app h out} : Application.run app h = some out ↔ Applied app h out := by
  refine ⟨applied,?_⟩
  rintro ⟨x,t,m,args,u,recv,known,_,valid,passed,ran,_⟩
  rw [Application.run,recv]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [known]
  dsimp only [Option.bind_some]
  rw [ite_eq_left valid,StringScripts.arguments_iff.mpr passed]
  exact ran.run

theorem call_iff {app h out t} :
    Flow.Runs machine (call app) h out t ↔ Applied app h out ∧ out.heap = t := by
  rw [Flow.Linear.runs_iff,call_effect,← applied_iff]
  cases app.run h with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some a =>
    constructor
    · intro hit; cases hit; exact ⟨rfl,rfl⟩
    rintro ⟨eq,rfl⟩
    cases eq
    rfl

end JsProof.Test262.StringBuild.BuildFlow
