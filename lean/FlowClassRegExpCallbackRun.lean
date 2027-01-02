import FlowClassRegExpCallbackPrepare

/-! A replacement function receives undefined as this. Its actuals depend
    on the current match. If it throws, its heap survives and conversion is skipped. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine)
open Flow.PatternProtocol (Methods Models)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess (Dispatches)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpProtocol.ProtocolFlow (observe observe_iff matcher matcher_models)
open RegExpMatch.AccessFlow (path_effect resolves)
open RegExpResult.ResultFlow (Build heap boot setupPlan create_iff)
open RegExpCursor.CursorFlow (literalFields record_effect)

def runOne (c : Installation) (b : Body) (s : Values.Text) (m : RegExpReplace.Material) :=
  Flow.ReplacementSchedule.call (table c.methods c.ctx.fn (handler b))
    (install c.ctx.prior c.ctx.fn (action b)).exec s m (.object c.ctx.fn)

theorem runOne_iff {c b s m h result t} : Runs machine (runOne c b s m) h result t ↔
    Outcome.Then (action b h .undef (RegExpReplace.parameters s m))
      (fun v u => let ops := (install c.ctx.prior c.ctx.fn (action b)).exec
                  Strings.Coerced ops.strings u v .string ops.strings.codec.asText) (result,t) :=
  (Flow.ReplacementSchedule.call_iff (ops := (install c.ctx.prior c.ctx.fn (action b)).exec)
    (models (lib := c.ctx.prior) c.calls c.ctx.fn (handler_iff b)) s m (.object c.ctx.fn)).trans
      (applies ..)

theorem abrupt {c : Installation} {b s m h e t}
    (thrown : Runs machine (handler b .undef (RegExpReplace.parameters s m)) h (.throwValue e) t) :
    Runs machine (runOne c b s m) h (.throwValue e) t :=
  runOne_iff.mpr (.thrown ((handler_iff ..).mp thrown))

def invokePlan (c : Installation) (b : Body) (s : Values.Text) :=
  (RegExpMatch.AccessFlow.path (path c.ctx)).bind fun _ => replace c b s

theorem invoke_iff {c b s h out t} : Runs machine (invokePlan c b s) h out t ↔
    Invoked c.ctx (action b) h s (out,t) := by
  rw [invokePlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,seen,called⟩
    obtain ⟨ok,rfl⟩ := (path_effect ..).run.mp seen
    exact ⟨resolves.mp ok,replace_iff.mp called⟩
  rintro ⟨seen,called⟩
  exact ⟨(),_,(path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩,replace_iff.mpr called⟩

end JsProof.Test262.RegExpCallback.CallbackFlow
