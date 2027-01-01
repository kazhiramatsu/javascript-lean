import FlowClassSlotVisit
import FlowClassLinearFallback
import FlowClassOrdinarySet
import FlowClassRemove
import FlowLinearIsolate
import Test262ArgumentProbe

/-! Each probe uses a fresh activation. Only the poison accessor may
    be called. Any other invocation invalidates the continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

abbrev Reply := Objects.Completion V

def activate (strict : Bool) (vs : List V) : Code Unit :=
  (ArgumentScripts.MapFlow.visible vs).bind fun o =>
  let f := if strict then poison else fn
  let first := o.put ArgumentScripts.calleeKey (ArgumentScripts.calleeDescriptor strict f)
  let obj := first.put (.symbol 0) (.data (.object iter) true false true)
  .read fun h => .write (h.allocate obj).2 (.done ())

theorem activated (strict vs) :
    effect (activate strict vs) initial = some ((),activation strict vs) := by
  rw [activate,sequence,ArgumentScripts.MapFlow.visible_effect]; rfl

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun f _ _ => if f == poison then .done .typeError
    else .read fun h => .write {h with extra := {h.extra with invalid := true}} (.done .typeError)

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire invoke := by
  intro f recv args h out t
  rw [Flow.Linear.runs_iff,fire]
  unfold invoke
  cases f == poison <;> rfl

def get (i : ObjectId) (k : Key) : Code Reply :=
  .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length

theorem get_effect (i k h) : effect (get i k) h = read h i k :=
  effect_of_implements (Flow.OrdinaryAccess.get_iff dispatch i k (.object i) h.nodes.length) h

def set (strict : Bool) (i : ObjectId) (slot : Slot) (v : V) : Code Reply :=
  .read fun h =>
  (Flow.OrdinaryAccess.set fire i slot.key v (.object i) h.nodes.length).bind fun out =>
    if strict then .read fun t => .done (strictResult v (out,t)).1
    else .done (out.map fun _ => v)

theorem set_effect (strict i slot v h) : effect (set strict i slot v) h = put strict h i slot v := by
  rw [set,effect,sequence,effect_of_implements
    (Flow.OrdinaryAccess.set_iff dispatch i slot.key v (.object i) h.nodes.length),put]
  cases Objects.set invoke h i slot.key v (.object i) h.nodes.length with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨_|_⟩|_|_,_⟩ <;> cases strict <;> rfl

def erase (strict : Bool) (slot : Slot) : Code Reply :=
  (Flow.OrdinaryAccess.remove arg slot.key).bind fun
  | .normal false => .done (if strict then .typeError else .normal (boolean false))
  | out => .done (out.map boolean)

theorem erase_effect (strict slot h) : effect (erase strict slot) h = remove strict h slot := by
  rw [erase,sequence,effect_of_implements
    (Flow.OrdinaryAccess.remove_iff arg slot.key),remove]
  cases Test262.Properties.delete h arg slot.key with
  | none => rfl
  | some p => rcases p with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

end JsProof.Test262.ArgumentProbes.ProbeFlow
