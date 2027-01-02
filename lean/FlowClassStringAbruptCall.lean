import FlowClassStringScopeCall
import Test262StringAbrupt

/-! A failed conversion returns the receiver and argument evaluation
    effects up to and including the throwing request. The same prefix
    suffices if the pure operation at the end is replaced by TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAbrupt.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (Code)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap arguments arguments_iff)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (strings string_models)
open Values (Text)

def invoke (p : Program) (ms : Methods) : Code (Strings.Trace State) :=
  (arguments (site p.method) p.call).bind fun a =>
    Flow.StringPlan.compile (strings ms) (ops ms) (p.method.plan a.1 a.2)

theorem invoke_iff {p : Program} {f : Frame} {v z events} :
    Runs machine (invoke p f.methods) f.heap ⟨.throwValue v,z,events⟩ z ↔
      Thrown p.method p.call f v z events := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,vs⟩,h,first,ran⟩
    have step := ((Flow.StringPlan.run_iff (string_models _)).mp ran).1
    have failure := step.threw rfl
    exact ⟨r,vs,h,arguments_iff.mp first,failure,failure.ignore,Strings.effects step⟩
  rintro ⟨r,vs,h,ready,step,_⟩
  exact ⟨(r,vs),h,arguments_iff.mpr ready,
    (Flow.StringPlan.run_iff (string_models _)).mpr ⟨step.executed,rfl⟩⟩

theorem final_heap {p ms h out t} (ran : Runs machine (invoke p ms) h out t) :
    out.heap = t := by
  obtain ⟨_,_,_,step⟩ := Runs.bind_iff.mp ran
  exact ((Flow.StringPlan.run_iff (string_models _)).mp step).2

theorem interrupted {p ms h v z events}
    (ran : Runs machine (invoke p ms) h ⟨.throwValue v,z,events⟩ z) :
    ∃ (A : Type) (r : Strings.Request A) (t : World) (prior : List Strings.Event),
      r.Evaluated (ops ms) t (.throwValue v,z) ∧ events = prior ++ [r.record (.throwValue v)] := by
  obtain ⟨_,_,_,_,step,_⟩ := (invoke_iff (f := ⟨h,ms⟩)).mp ran
  exact step.last

end JsProof.Test262.StringAbrupt.AbruptFlow
