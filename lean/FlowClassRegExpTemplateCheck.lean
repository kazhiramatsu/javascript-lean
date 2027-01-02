import FlowClassRegExpTemplateCall
import FlowSeries

/-! All assertions in a row share one matcher and see prior writes to
    its lastIndex and to match result objects. -/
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

def assertion (x : Frame) (r : Row) : Code Unit :=
  (call r.call x).bind fun actual => expectTrue (decide (actual = r.expected))

theorem assertion_iff {x r h t} :
    Runs machine (assertion x r) h () t ↔ Called r.call x h r.expected t := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,hit,done⟩
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp done
    cases of_decide_eq_true valid
    exact called_iff.mp hit
  exact fun ok => ⟨_,_,called_iff.mpr ok,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def verify (x : Frame) (rows : List Row) := Flow.Series.compile (assertion x) rows

theorem verified_rows {x rows h t} : Runs machine (verify x rows) h () t ↔ Checked rows x h t := by
  unfold verify
  induction rows generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun ran => by cases ran; rfl⟩
  | cons r rows ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,more⟩
      exact .cons (assertion_iff.mp first) (ih.mp more)
    intro ran
    cases ran with
    | cons first more => exact ⟨_,assertion_iff.mpr first,ih.mpr more⟩

theorem reused {x rows more h t} :
    Runs machine (verify x (rows ++ more)) h () t ↔
      ∃ u, Checked rows x h u ∧ Checked more x u t := by
  rw [verify,Flow.Series.append]
  exact ⟨fun ⟨u,a,b⟩ => ⟨u,verified_rows.mp a,verified_rows.mp b⟩,
    fun ⟨u,a,b⟩ => ⟨u,verified_rows.mpr a,verified_rows.mpr b⟩⟩

end JsProof.Test262.RegExpTemplate.TemplateFlow
