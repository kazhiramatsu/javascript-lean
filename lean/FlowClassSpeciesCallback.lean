import FlowClassSpeciesCommand
import FlowClassCallbackHookProgram

/-! The shared callback algorithm runs the structural Get, Has,
    invocation, species and creation programs on the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def convert : V → ResultCode ArraySearch.Offset
  | .primitive (.number x) => .done (.normal (ArraySearch.truncate x))
  | _ => .blocked "expected numeric length"

theorem convert_effect (v h) : effect (convert v) h = base.convert h v := by
  cases v with
  | primitive d => cases d <;> rfl
  | _ => rfl

def callback (c : ArrayCallback.Invocation) : ResultCode V :=
  match c.callback with
  | .object i => invoke i c.thisArg c.args
  | _ => .blocked "non-object callback"

theorem callback_effect (c h) : effect (callback c) h = SpeciesScripts.callback h c := by
  rw [callback,SpeciesScripts.callback]
  cases c.callback with
  | object i => exact invoke_effect i c.thisArg c.args h
  | _ => rfl

def hooks : Flow.Callback.Replacement.Methods State where
  base := ⟨fun _ => .blocked "primitive receiver",load,has,convert⟩
  invoke := callback
  allocate := allocate
  create := define

theorem hooks_ok : Flow.Callback.Replacement.Models hooks ops := by
  constructor
  · constructor
    · intro _ h o t
      rw [Flow.Linear.runs_iff]
      rfl
    · exact models.get
    · intro i k h a t
      rw [Flow.Linear.runs_iff,hooks,has_effect]
      rfl
    · intro v h a t
      rw [Flow.Linear.runs_iff,hooks,convert_effect]
      rfl
  · intro c h o t
    rw [Flow.Linear.runs_iff,hooks,callback_effect]
    rfl
  · exact fun i n => Flow.SpeciesChoice.create_iff models i n
  · intro i k v h o t
    rw [Flow.Linear.runs_iff,hooks,define_effect]
    rfl

def loop (i : ObjectId) (m : ArrayCallback.Method) (cb : V) : ResultCode V :=
  Flow.Callback.Replacement.invoke hooks ops ⟨m,.object i,cb,none⟩ budget

theorem loop_effect (i m cb h) :
    effect (loop i m cb) h = ArrayCallback.invoke ops h ⟨m,.object i,cb,none⟩ budget :=
  Flow.Linear.effect_of_implements
    (Flow.Callback.Replacement.invoke_iff hooks_ok ⟨m,.object i,cb,none⟩ budget) h

theorem loop_trace {i m cb h c t} :
    Runs machine (loop i m cb) h c t ↔ Traced h i m cb (c,t) := by
  rw [Flow.Linear.runs_iff,loop_effect,ArrayCallback.invoke_iff]
  exact Iff.rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow
