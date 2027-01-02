import FlowClassStringVisitProgram

/-! A replay witness includes the exact setup, string plan and both checks. It determines the completed VM execution for every output, with no hidden choice of heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

open StringScripts.StringFlow (observed_iff)

def Replay (p : Program) (i : ObjectId) (x : Frame) (out : Strings.Trace State) :=
  setup p.layout = some (i,x) ∧
    x.heap.extra.read p.layout.receiver = some (.object i) ∧
    (p.method.plan (.object i) []).run (ops x.methods i) x.heap = some out ∧
    p.expected.test out = true ∧ p.observations.all (agrees x.heap out.heap) = true

theorem replay_iff {p i x out} : Trace p i x out ↔ Replay p i x out := by
  rw [trace_iff]
  constructor
  · rintro ⟨init,read,ran,result,log,wrote,matched⟩
    exact ⟨setup_iff.mpr init,read,Strings.run_iff.mpr ran,observed_iff.mpr result,
      (agreed_iff wrote).mpr matched⟩
  rintro ⟨init,read,done,result,matched⟩
  have ran := Strings.run_iff.mp done
  obtain ⟨log,wrote⟩ := retained ran
  exact ⟨setup_iff.mp init,read,ran,observed_iff.mp result,log,wrote,(agreed_iff wrote).mp matched⟩

theorem passed {p i x out} (hit : Trace p i x out) : check p = true := by
  obtain ⟨init,read,ran,result,matched⟩ := replay_iff.mp hit
  delta check
  rw [init]
  dsimp only
  rw [decide_eq_true read,ran]
  dsimp only
  rw [result,matched]
  rfl

end JsProof.Test262.StringVisit.VisitFlow
