import FlowClassRegExpTemplateCreate

/-! A construction witness fixes both input conversions. Failed or
    oversize conversions cannot lead to a ready pattern. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)

theorem converted (s : Text) (h : World) :
    Strings.toText factory.strings h (text s) =
    (if Strings.allowed s then some (.normal s,h) else none) := by
  change (if Strings.allowed s then some (Completion.normal s) else none).map
    (fun v => (v,h)) = _
  cases Strings.allowed s <;> rfl

theorem sizes {direct s f h x t} (made : Created direct s f h x t) :
    Strings.allowed s = true ∧ Strings.allowed f = true := by
  have ok := RegExpConstructor.initialize_iff.mpr made.complete
  rw [RegExpConstructor.initPattern] at ok
  have pat : RegExpConstructor.convert factory (h.allocate (RegExpConstructor.raw StringFlags.prototype)).2 (text s) =
      (if Strings.allowed s then some (.normal s,(pending h).2) else none) :=
    converted s (pending h).2
  rw [pat] at ok
  cases hs : Strings.allowed s <;> rw [hs] at ok
  · cases ok
  rw [ite_eq_left rfl] at ok
  change Outcome.after (Strings.toText factory.strings (pending h).2 (text f))
    (RegExpConstructor.write factory x.id s) = _ at ok
  rw [converted] at ok
  cases hf : Strings.allowed f <;> rw [hf] at ok
  · cases ok
  exact ⟨rfl,rfl⟩

theorem created_iff {direct s f h x t} :
    Runs machine (instantiate direct s f) h x t ↔ Created direct s f h x t := by
  rw [Flow.Linear.runs_iff,created_effect]
  refine ⟨created,fun made => ?_⟩
  have fresh := made.newTarget
  obtain ⟨outer,inner⟩ := sizes made
  rw [create,resolves.mpr made.references,outer,inner,ite_eq_left (by decide : (true && true && true) = true),made.code]
  obtain ⟨first,last⟩ := made.inputs
  cases x
  dsimp only at first last fresh
  subst_vars
  rw [fresh]
  rfl

end JsProof.Test262.RegExpTemplate.TemplateFlow
