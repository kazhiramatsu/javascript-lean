import JModelRequests
import FlowOptionalFile
import FlowClassSearchFile
import FlowAsyncIteratorIsolationFile
import FlowAsyncIteratorMapFile
import FlowAsyncIteratorConstructFile

/-!
For array search, reductions of Math.pow must restore the exact input
tokens and the permitted offset list. The parser consumes the reduced
tokens for every admissible engine. Optional chains preserve their
event order and grouping in the VM.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

open SearchScripts in
theorem search_power {uses} :
    SearchScripts.Power.Pass uses mode src ↔
      Accepted sys s SearchScripts.lexAll some mode src (fun ts =>
        ∃ ps ss, ps.flatMap Power.Piece.input = ts.map Lex.Token.kind ∧
          Power.calls ps = uses ∧
          ∀ f, (uses ≠ [] → Objects.Compound.Power.ExactAt f 2 32) →
            Power.Reduced f ps ∧
            Flow.Runs sys (resolveInput
              (Parser.statements ts.length (ps.flatMap Power.Piece.output))) s ss s ∧
            ss ≠ [] ∧ SearchFlow.Checked ss) := by
  rw [accepted_iff, ← SearchFlow.pass_iff]
  constructor
  · rintro ⟨ts,ps,ss,lexed,restored,calls,all⟩
    refine ⟨ts,ts,lexed,rfl,ps,ss,restored,calls,fun f exactAt => ?_⟩
    obtain ⟨reduced,parsed,ne,ran⟩ := all f exactAt
    exact ⟨reduced,resolve_iff.mpr parsed,ne,ran⟩
  · rintro ⟨ts,_,lexed,eq,ps,ss,restored,calls,all⟩
    cases eq
    refine ⟨ts,ps,ss,lexed,restored,calls,fun f exactAt => ?_⟩
    obtain ⟨reduced,parsed,ne,ran⟩ := all f exactAt
    exact ⟨reduced,resolve_iff.mp parsed,ne,ran⟩

theorem optional_chain :
    ChainFlow.Pass mode src ↔
      Accepted sys s ChainFlow.lex ChainFlow.parse mode src
        ChainFlow.Machine.File := by
  rw [accepted_iff, ← ChainFlow.Machine.pass_iff]
  rfl

theorem async_array_isolation :
    AsyncIteratorIsolation.Pass mode src ↔
      Accepted sys s AsyncIteratorIsolation.lexAll AsyncIteratorIsolation.parse mode src
        (fun p => ∃ t, AsyncIteratorIsolationComposition.Trace p t) := by
  rw [← AsyncIteratorIsolationComposition.pass_iff]
  exact execution

theorem async_array_map {kind} :
    AsyncIteratorMap.Pass kind mode src ↔
      Accepted sys s AsyncIteratorMap.lexAll AsyncIteratorMap.parse mode src
        (fun p => ∃ t, AsyncIteratorMapComposition.Response kind p t) := by
  rw [← AsyncIteratorMapComposition.pass_iff]
  exact execution

theorem async_array_construct {reversed} :
    AsyncIteratorConstruct.Pass reversed mode src ↔
      Accepted sys s AsyncIteratorConstruct.lexAll AsyncIteratorConstruct.parse mode src
        (fun p => ∃ t, AsyncIteratorConstructComposition.Response reversed p t) := by
  rw [← AsyncIteratorConstructComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
