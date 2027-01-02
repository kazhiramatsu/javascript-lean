import FlowClassMatcherBody

/-! Separate the identity and exact call-count checks from the argument
    comparisons. Include small-step property reads for every captured slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMatcher.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open StringFlags (Scope Realm prototype)
open StringFlags.FlagFlow (handler handles lookup_iff probe probe_iff allocation)
open RegExpContext.ContextFlow (Plan heapCell allocate)

def inspect (p : Script) (i : ObjectId) : Objects.Completion (Option V) → Code Unit
  | .normal (some v) => .read fun h =>
    (expectTrue (decide (v = result ∧ v ≠ .object i ∧ h.extra.count "call" = 1))).bind fun _ =>
      (expectTrue (decide ((p.input i).actuals.length = p.observations.length ∧
        (p.input i).actuals = p.observations.values.map Objects.Value.primitive))).bind fun _ =>
          expectTrue (p.observations.count.all (fun n => decide (h.extra.count "call" = n)))
  | _ => .blocked "expected a completed hook"

theorem inspect_effect (p i c h) : Confirms h (inspect p i c) (observe p i (c,h)) := by
  rcases c with (_|v)|_|_
  · rfl
  · exact (Confirms.test _ _).conj ((Confirms.test _ _).conj (Confirms.test _ _))
  · rfl
  · rfl

theorem accepts {p i r t} (rec : Recorded p i r t) :
    observe p i (.normal (some result),t) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨rfl,rec.receiver,rec.calls⟩,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨rec.length,rec.arguments⟩,?_⟩⟩
  cases eq : p.observations.count with
  | none => rfl
  | some n => exact decide_eq_true (rec.count n eq)

theorem arguments {p i r t} (rec : Recorded p i r t) :
    ∃ before u, Strings.Protocol.getV (ops r.scope) before (p.input i) =
      some (.normal closure,u) ∧
      StringHook.HookFlow.Slots u (.object i) (p.input i).actuals t := by
  obtain ⟨before,u,read,saved⟩ := rec.saved
  exact ⟨before,u,read,StringHook.HookFlow.slots_iff.mpr saved⟩

end JsProof.Test262.StringMatcher.MatcherFlow
