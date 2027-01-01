import FlowSpecs
import FlowClassToPrimitiveExotic

/-!
Compare the two conversion plans directly. A generic Test262 program
runs on a heap. A source program also has frames and a receiver. It must
return the same result and final heap and restore both caller components.
The source hypotheses mention only operations actually reached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.FlowBridge
open Flow

variable {Q R A : Type} {vm : Flow.System Flow.Heap Q R} {sys : Flow.Machine}
  {s t : World} {p : Action A} {q : Flow.ObjectEffect.Code Flow.Slots Q R A}
  {step : Effect.Step Flow.Heap (Objects.Completion A)} {out : Exit A}

theorem coincide (source : Flow.Proxy.Agrees sys p s (step s.heap))
    (profile : Effect.Implements vm q step) :
    Runs sys p s out t ↔
      ∃ c h, Runs vm q s.heap c h ∧ out = Flow.Proxy.lift c ∧ t = {s with heap := h} := by
  rw [source.iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr profile.symm Iff.rfl

variable {m : Module} {ops : Objects.Conversion.Operations Flow.Slots}
  {methods : Coercion.Methods Flow.Slots Q R} {i : Nat} {k : Flow.Key}
  {hint : Objects.Conversion.Hint} {pref : Option Objects.Conversion.Hint}
  {sym : Nat} {x : Flow.Val} {reply : Flow.Reply}

theorem try_conversion {r : Exit (Option Val)}
    (model : Coercion.Models vm methods ops)
    (ready : SourceConversion.AttemptReady sys m ops s i k) :
    Runs sys (SourceConversion.attempt m i k) s r t ↔
      ∃ c h, Runs vm (Coercion.attempt methods i k) s.heap c h ∧
        r = Flow.Proxy.lift c ∧ t = {s with heap := h} :=
  coincide (SourceConversion.attempt_agrees ready) (Coercion.attempt_iff model i k)

theorem ordinary_conversion (model : Coercion.Models vm methods ops)
    (ready : SourceConversion.OrdinaryReady sys m ops s i hint) :
    Runs sys (SourceConversion.ordinary m i hint) s reply t ↔
      ∃ c h, Runs vm (Coercion.ordinary methods i hint) s.heap c h ∧
        reply = Flow.Proxy.lift c ∧ t = {s with heap := h} :=
  coincide (SourceConversion.ordinary_agrees ready) (Coercion.ordinary_iff model i hint)

theorem convert_value (model : Coercion.Models vm methods ops)
    (ready : SourceConversion.Ready sys m ops sym s pref x) :
    Runs sys (SourceConversion.primitive m pref x) s reply t ↔
      ∃ c h, Runs vm (Coercion.run methods sym pref x) s.heap c h ∧
        reply = Flow.Proxy.lift c ∧ t = {s with heap := h} :=
  coincide (SourceConversion.agrees ready) (Coercion.run_iff model sym pref x)

end JsProof.JSCert.FlowBridge
