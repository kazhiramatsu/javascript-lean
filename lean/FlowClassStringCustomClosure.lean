import FlowClassStringCustomStart

/-! The body of a local-function-returning method hoists its declaration first. This allocation always follows the executable path, even for relationally chosen enclosing heaps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

def body : StringCustom.Code → Flow.Linear.Code World (Objects.Completion V)
  | .closed b => StringSplitOrder.OrderFlow.body b
  | .localFunction => allocate.bind fun ids => .done (.normal (.object ids.1))

theorem body_effect (c h) : effect (body c) h = some (invoke h c) := by
  cases c with
  | closed b => exact StringSplitOrder.OrderFlow.body_effect b h
  | localFunction =>
    rw [body,sequence,StringOverride.OverrideFlow.allocate_effect]
    rfl

def dispatch (ms : Methods) (fn recv : V) :=
  match find ms fn with
  | some c => body c
  | none => StringOverride.OverrideFlow.dispatch [] fn recv

theorem dispatch_effect (ms fn recv args h) :
    effect (dispatch ms fn recv) h = call ms h fn recv args := by
  rw [dispatch,call]
  cases find ms fn with
  | some c => exact body_effect c h
  | none => exact StringOverride.OverrideFlow.dispatch_effect ..

def methods (ms : Methods) : Flow.Coercion.Methods State Empty Empty :=
  {StringOverride.OverrideFlow.methods [] with
    callable := fun h fn => (find ms fn).isSome ||
      (StringOverride.OverrideFlow.methods []).callable h fn
    call := fun fn recv _ => dispatch ms fn recv}

theorem models (ms) :
    Flow.Coercion.Models machine (methods ms) (realm ms).ops.conversion := by
  refine ⟨(StringOverride.OverrideFlow.models []).get,fun _ _ => rfl,?_⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,methods]
  exact (dispatch_effect ms fn recv args h) ▸ Iff.rfl

end JsProof.Test262.StringCustom.CustomFlow
