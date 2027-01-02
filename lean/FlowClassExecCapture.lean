import FlowClassExecInstall
import FlowClassRegExpGeneratorResult
import Test262RegExpExecApply

/-! Capture the matcher first and install the replacement afterward.
    The handler sees the generator's actual request and still owns the updated realm. -/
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

open RegExpIterator.CloneFlow (launch launch_iff)

structure Active (A : Type) where
  generator : ObjectId
  request : RegExpExec.Request
  installed : Handler A

def begin (x : Input) (b : Change A) : Plan (Active A) :=
  (launch x).bind fun p =>
  (update b).bind fun handler => .done ⟨p.1,p.2,handler⟩

theorem begin_iff {a} :
    Runs machine (begin x b) initial a u ↔
      Created x ∧ ∃ handler, Installed x.create b handler ∧
        a = ⟨generatorId,x.request,handler⟩ ∧ u = handler.realm := by
  rw [begin,Runs.bind_iff]
  constructor
  · rintro ⟨⟨id,q⟩,_,generated,rest⟩
    obtain ⟨fresh,rfl,rfl,rfl⟩ := launch_iff.mp generated
    obtain ⟨handler,_,wrote,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨fresh,handler,(update_iff.mp wrote).1,rfl,(update_iff.mp wrote).2⟩
  rintro ⟨fresh,handler,installed,rfl,rfl⟩
  exact ⟨_,_,launch_iff.mpr ⟨fresh,rfl,rfl,rfl⟩,
    .bind (update_iff.mpr ⟨installed,rfl⟩) .done⟩

end JsProof.Test262.RegExpActions.ActionFlow
