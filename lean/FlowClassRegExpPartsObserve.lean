import FlowClassRegExpItemChecks
import FlowClassRegExpSharedObserve
import FlowClassRegExpSplitInvoke
import Test262RegExpPartsObserve

/-! Split preserves the origin of every returned array. Require an
    actual object in the output heap before using that lemma. A thrown
    constructor or accessor instead takes the ordinary error path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpParts.PartsFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpItems.ItemFlow (existsAt exists_effect present goals goals_iff)
open RegExpProtocol (Slot Instance)
open StringCast (Frame Registry Fields)
open Values (Text)

def observe : Expected → Objects.Completion V → Code Unit
  | .array gs,.normal (.object i) => (existsAt i).bind fun _ => goals i gs
  | .array _,_ => .blocked "expected an array"
  | .failure b,out => RegExpProtocol.ProtocolFlow.observe (.failure b) out
  | .ignore,out => RegExpProtocol.ProtocolFlow.observe .ignore out

theorem observe_iff {lib : RegExpSplit.Ops State} {h v arg lim out t e u}
    (proto : lib.prototype = 1)
    (hit : RegExpSplit.Applied lib h v arg lim (out,t)) :
    Runs machine (observe e out) t () u ↔ Observed e (out,t) u := by
  constructor
  · intro ran
    cases e with
    | failure b => exact .failed (RegExpProtocol.ProtocolFlow.observe_iff.mp ran)
    | ignore => exact .ignored (RegExpProtocol.ProtocolFlow.observe_iff.mp ran)
    | array gs =>
      rcases out with (_|i|_)|_|_ <;> try solve | cases ran
      obtain ⟨_,w,read,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨there,rfl⟩ := (exists_effect ..).run.mp read
      cases node : w.node i with
      | none => rw [node] at there; cases there
      | some o =>
        have valid := RegExpSplit.classified hit node
        rw [proto] at valid
        obtain ⟨all,rfl⟩ := (goals_iff valid).mp rest
        exact .array valid all
  intro ok
  cases ok with
  | array valid all =>
    exact .bind ((exists_effect ..).run.mpr ⟨present valid,rfl⟩) ((goals_iff valid).mpr ⟨all,rfl⟩)
  | failed pass => exact RegExpProtocol.ProtocolFlow.observe_iff.mpr pass
  | ignored pass => exact RegExpProtocol.ProtocolFlow.observe_iff.mpr pass

def applyPlan (m : Flow.SplitSchedule.Table State Empty Empty) (ops : RegExpSplit.Ops State)
    (v arg lim : V) (e : Expected) : Code Unit :=
  (Flow.SplitSchedule.invoke m ops v arg lim).bind (observe e)

theorem apply_iff {lib : RegExpSplit.Ops State} {m v arg lim e h t}
    (ok : Flow.SplitSchedule.Valid machine m lib) (proto : lib.prototype = 1) :
    Runs machine (applyPlan m lib v arg lim e) h () t ↔
      ∃ out, RegExpSplit.Applied lib h v arg lim out ∧ Observed e out t := by
  rw [applyPlan,Runs.bind_iff]
  constructor
  · rintro ⟨code,u,first,last⟩
    have hit := (Flow.SplitSchedule.applied ok).mp first
    exact ⟨_,hit,(observe_iff proto hit).mp last⟩
  rintro ⟨⟨code,u⟩,hit,seen⟩
  exact ⟨code,u,(Flow.SplitSchedule.applied ok).mpr hit,(observe_iff proto hit).mpr seen⟩

end JsProof.Test262.RegExpParts.PartsFlow
