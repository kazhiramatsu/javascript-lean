import FlowClassRegExpCallbackInstall
import FlowClassRegExpCursorSetup
import Test262RegExpCallback

/-! Replacement calls take the argument list computed for the current
    match. Function-valued fields allocate fresh methods in order. They are
    visible to subsequent conversions through the dynamic method table. -/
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

def handler : Body → Handler
  | .halt => fun _ _ => StringScripts.StringFlow.raise
  | .constant d => fun _ _ => .done (.normal (.primitive d))
  | .formal n => fun _ args => .done (.normal (RegExpClosures.formal args n))
  | .create xs => fun _ _ => (literalFields xs).bind fun i => .done (.normal (.object i))

theorem handler_effect (b self args h) :
    effect (handler b self args) h = action b h self args := by
  cases b with
  | create xs =>
    rw [handler,sequence,record_effect,action]
    cases RegExpMatch.fields h xs <;> rfl
  | _ => rfl

theorem handler_iff (b self args) :
    Implements machine (handler b self args) (fun h => action b h self args) := by
  intro h out t
  rw [Flow.Linear.runs_iff,handler_effect]

structure Installation where
  ctx : Context
  methods : Methods State Empty Empty
  calls : Models machine methods ctx.prior.exec
  sets : Dispatches machine fire ctx.prior.exec.setter

def replace (c : Installation) (b : Body) (s : Values.Text) : OutcomeCode V :=
  Flow.ReplacementSchedule.replace (table c.methods c.ctx.fn (handler b)) fire
    (install c.ctx.prior c.ctx.fn (action b)) RegExpReplace.unboxed RegExpSubstitution.budget
    (.object c.ctx.rx) (RegExpResult.text s) (.object c.ctx.fn)

theorem replace_iff {c b s h out t} : Runs machine (replace c b s) h out t ↔
    RegExpSubstitution.Applied (install c.ctx.prior c.ctx.fn (action b)) h
      (.object c.ctx.rx) (RegExpResult.text s) (.object c.ctx.fn) (out,t) :=
  Flow.ReplacementSchedule.executed (lib := install c.ctx.prior c.ctx.fn (action b))
    (models (lib := c.ctx.prior) c.calls c.ctx.fn (handler_iff b)) c.sets

end JsProof.Test262.RegExpCallback.CallbackFlow
