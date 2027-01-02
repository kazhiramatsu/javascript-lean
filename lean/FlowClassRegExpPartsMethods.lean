import FlowClassRegExpPartsObserve
import FlowClassRegExpCloneMethods
import FlowClassRegExpSharedEngine

/-! Default species uses the original source and the receiver's
    freshly read flags. Matchers must belong to the clone and use
    the admitted sticky program for that clone. -/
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

open Flow.Effect (Implements)
open RegExpMatchAll (Matcher)
open StringFlags.FlagFlow (constructorTable constructor_models)
open StringMatchIterator (ctor builtinExec)
open RegExpProtocol.ProtocolFlow (base base_models)
open RegExpCoercion.CoerceFlow (native native_iff)

def construct (scope : StringFlags.Scope) (p : Option Literal) (c i : ObjectId)
    (f : Text) : OutcomeCode Matcher :=
  fetch p fun r =>
    insist (decide (c = ctor)) <|
      Flow.PatternConstruction.clone (constructorTable scope) (intrinsic scope i r) i f

theorem constructed (scope p c i f) :
    Implements machine (construct scope p c i f) (fun h => build scope p h c i f) := by
  intro h out t
  cases p with
  | none => exact Implements.blocked _
  | some r =>
    dsimp only [construct,fetch,insist,build,Option.bind_eq_bind,Option.bind_some]
    by_cases yes : c = ctor
    · rw [ite_eq_left (decide_eq_true yes),ite_eq_left yes]
      exact Flow.PatternConstruction.clone_iff
        (ops := intrinsic scope i r) (constructor_models scope _ _) i f
    rw [ite_eq_right (fun ok => yes (of_decide_eq_true ok)),ite_eq_right yes]
    exact Implements.blocked _

def table (src : Option Instance) (p : Option Literal) (ms : Registry) :
    Flow.SplitSchedule.Table State Empty Empty :=
  let scope := RegExpMatches.scope src
  ⟨⟨StringCast.CastFlow.conversion ms,native scope,construct scope p⟩,
    fun r => Flow.PatternProtocol.install (base ms) (RegExpThrow.ops ms)
      (fun i => p.bind fun x => x.code r i) builtinExec,
    fun _ => fire⟩

theorem table_iff (src p ms) :
    Flow.SplitSchedule.Valid machine (table src p ms) (ops src p ms) :=
  ⟨⟨StringCast.CastFlow.models ms,native_iff _,constructed _ p⟩,
    fun r => Flow.PatternProtocol.installed (base_models ms)
      (fun i => p.bind fun x => x.code r i) builtinExec,fun _ => fires⟩

end JsProof.Test262.RegExpParts.PartsFlow
