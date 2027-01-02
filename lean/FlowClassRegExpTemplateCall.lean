import FlowClassRegExpTemplateEngine

/-! Resolve the method, call the protocol with the original receiver, then
    require a successful String result. Only this result is compared. -/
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

open StringMethodLoan.LoanFlow (resolve resolve_iff lookup_effect resolved_iff)

theorem found {m h v t} :
    StringMethodLoan.Resolved m h v t ↔ StringTrim.locate m h v = some t := by
  refine ⟨fun got => ?_,StringTrim.located⟩
  have same := Flow.Linear.runs_iff.mp (resolved_iff.mpr got)
  rw [lookup_effect] at same
  rw [StringTrim.locate,same]
  simp only [guard,Option.bind_eq_bind,Option.bind_some,ite_true]
  rfl

def call (a : Call) (x : Frame) : Code Text :=
  (resolve (site a.all) (text a.subject)).bind fun _ =>
    (Flow.StringProtocol.run .es2025 (methods x) (protocol x) (a.request x)).bind fun
    | .normal (some (.primitive (.text s))) => .done s
    | _ => .blocked "expected the replacement string"

theorem called_iff {a x h s t} :
    Runs machine (call a x) h s t ↔ Called a x h s t := by
  constructor
  · intro ran
    obtain ⟨_,u,seen,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨v,w,result,done⟩ := Runs.bind_iff.mp rest
    have entry := found.mp (resolve_iff.mp seen)
    have invoke := (Flow.StringProtocol.run_iff (models x) ..).mp result
    rcases v with (_|_|_) <;> try solve | cases done
    rename_i value
    rcases value with _|((_ | _ | _ | _ | _ | _) | _ | _) <;> try solve | cases done
    cases done
    exact called (Assign.bind_some_iff.mpr ⟨_,entry,
      Assign.bind_some_iff.mpr ⟨_,invoke,rfl⟩⟩)
  intro ok
  obtain ⟨u,seen,entered⟩ := ok.string
  exact .bind (resolve_iff.mpr seen)
    (.bind ((Flow.StringProtocol.executed (models x)).mpr entered) .done)

end JsProof.Test262.RegExpTemplate.TemplateFlow
