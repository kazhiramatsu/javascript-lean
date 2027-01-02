import FlowClassStringPatternReplaceStart
import FlowClassRegExpReplace

/-! Share the replacement schedule between templates and function
    callbacks. Resolve the regexp hook after evaluating the second
    operand. Only an actual text return satisfies the assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternReplace.ReplaceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpProtocol (Instance)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Values (Text)

abbrev Engine := Flow.PatternProtocol.Methods State Empty Empty

def replace (m : Engine) (lib : Ops) (r : Instance) (s : Text) (v : V) : OutcomeCode V :=
  Flow.ReplacementSchedule.replace m fire lib RegExpReplace.unboxed RegExpSubstitution.budget
    (.object r.context.id) (text s) v

def verify (m : Engine) (lib : Ops) (r : Instance) (s : Text) (v : V) (want : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.check (hook r)).bind fun _ =>
    (replace m lib r s v).bind fun out => expectTrue (decide (out = .normal (text want)))

variable {m : Engine} {lib : Ops}

theorem verify_iff (ok : Flow.PatternProtocol.Models machine m lib.exec)
    (set : Flow.OrdinaryAccess.Dispatches machine fire lib.exec.setter)
    {r s v want h t} :
    Runs machine (verify m lib r s v want) h () t ↔ Invoked lib r h s v want t := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,hit,rest⟩
    obtain ⟨resolved,rfl⟩ := (check_effect ..).run.mp hit
    obtain ⟨out,z,call,seen⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp seen
    rw [of_decide_eq_true eq] at call
    exact ⟨nonnull _,checked.mp resolved,
      (Flow.ReplacementSchedule.executed (lib := lib) ok set).mp call⟩
  rintro ⟨_,read,called⟩
  exact ⟨(),_,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩,
    .bind ((Flow.ReplacementSchedule.executed (lib := lib) ok set).mpr called)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

end JsProof.Test262.StringPatternReplace.ReplaceFlow
