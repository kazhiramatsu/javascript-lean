import FlowClassRegExpSetObserve
import FlowSeries

/-! The heap selected by each row is threaded into the remainder.
    Splitting a script retains both its heap and its full flag table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSetSite.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms effect_of_implements)
open Flow.Effect (Implements)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode)
open StringFlags (Realm Scope)
open RegExpModifier (canEnter proto initial)
open RegExpModifier.ModifierFlow (scopeAfter valid_string)
open RegExpModifier.CompileFlow (instantiate instantiate_effect)
open RegExpContext.ContextFlow (heapCell Plan inspectPlan inspect_effect checked_exec_iff)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Values (Text)
variable {α : Type} {m : Language α}
variable {engine : Engine α}

def row (m : Language α) (engine : Engine α) (c : Row) : Plan Unit :=
  (createPlan m c.source).bind fun a =>
    heapCell.embed (evaluate engine a.1 a.2 c.query)

theorem row_iff (ok : Models engine m) {r c t} :
    Runs machine (row m engine c) r () t ↔
    ∃ p i u h, createRx m r c.source = some (p,i,u) ∧
      observe m p i u.heap c.query = some h ∧ {u with heap := h} = t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨⟨p,i⟩,u,created,seen⟩
    obtain ⟨h,observed,eq⟩ := heapCell.frame.mp seen
    exact ⟨p,i,u,h,create_iff.mp created,observed_iff.mpr ((evaluate_iff ok).mp observed),eq⟩
  rintro ⟨p,i,u,h,created,observed,rfl⟩
  exact ⟨(p,i),u,create_iff.mpr created,heapCell.frame.mpr
    ⟨h,(evaluate_iff ok).mpr (observed_iff.mp observed),rfl⟩⟩

def Trace (m : Language α) (engine : Engine α) (r : Realm) (cs : Program) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (row m engine) cs) r)
    (Flow.VM.start (.done ()) t)

theorem append {r t cs tail} :
    Trace m engine r (cs ++ tail) t ↔ ∃ u, Trace m engine r cs u ∧ Trace m engine u tail t :=
  Flow.Series.trace_append

theorem trace_iff (ok : Models engine m) {r cs t} : Trace m engine r cs t ↔ execute m r cs = some t := by
  rw [Trace,Flow.VM.execution_iff]
  induction cs generalizing r with
  | nil =>
    rw [Flow.Series.empty,execute]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,execute]
    constructor
    · rintro ⟨mid,first,tail⟩
      obtain ⟨p,i,u,h,created,checked,rfl⟩ := (row_iff ok).mp first
      rw [created]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [checked]
      exact ih.mp tail
    · intro done
      obtain ⟨⟨p,i,u⟩,created,rest⟩ := Assign.bind_some_iff.mp done
      obtain ⟨h,checked,tail⟩ := Assign.bind_some_iff.mp rest
      exact ⟨_,(row_iff ok).mpr ⟨p,i,u,h,created,checked,rfl⟩,ih.mpr tail⟩

end JsProof.Test262.RegExpSetSite.SiteFlow
