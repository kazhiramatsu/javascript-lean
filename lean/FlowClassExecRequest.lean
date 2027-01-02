import FlowClassExecMethod

/-! Look up next on the actual generator. The subsequent call sees the
    private matcher, its dynamic exec route, and the caller's subject. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

variable {port : Port A} {f : Callback A} {phase : RegExpExec.Phase}

def enter (a : Active A) (port : Port A) (f : Callback A) (phase : RegExpExec.Phase) :=
  AdvanceFlow.enter (table a.installed port) (operations a.installed f)
    a.generator a.request phase

theorem enter_iff (ok : Implements port f) {out} :
    Runs machine (enter ⟨generatorId,x.request,y⟩ port f phase) y.realm.heap out t ↔
      Resumed x y f phase (out,t) := by
  rw [enter,AdvanceFlow.enter_iff (models ok y) fires]
  exact ⟨fun ⟨w,read,call⟩ => ⟨w,read,rfl,call⟩,
    fun ⟨w,read,_,call⟩ => ⟨w,read,call⟩⟩

theorem resumed_iff {out} :
    resume x y f phase = some out ↔ Resumed x y f phase out := by
  refine ⟨resumed,?_⟩
  rintro ⟨w,read,_,call⟩
  rw [resume,AdvanceFlow.located.mpr read]
  exact RegExpExec.request_iff.mpr call

end JsProof.Test262.RegExpActions.ActionFlow
