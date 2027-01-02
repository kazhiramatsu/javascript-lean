import FlowTypedSequenceGrid

/-! Refine static call frames with a VM dispatcher. The IsCallable
guard runs before the callback. All other frames keep the same port,
including the iterator-result protocol and the destination writes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}
open Objects.TypedArrays
open Objects.TypedArrays.Static (Action Frame)
open Objects (Heap)
open Flow.OrdinaryAccess (Dispatches)
open Flow.Linear (effect sequence effect_of_implements)
abbrev Handler (S : Type) :=
  Objects.ObjectId → Objects.Value → List Objects.Value → Code (Heap S) (Objects.Completion Objects.Value)

variable {port : Port S} {ops : Ops S} {fire : Handler S} {ctx : Context}

def apply (fire : Handler S) (ops : Ops S) (fn self : Objects.Value) (args : List Objects.Value) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  match fn with
  | .object id => .read fun h =>
    if ops.hooks.callable h id then fire id self args else .done .typeError
  | _ => .done .typeError

theorem apply_effect (ok : Dispatches machine fire ops.hooks.call)
    (fn self : Objects.Value) (args : List Objects.Value) (h : Heap S) :
    effect (apply fire ops fn self args) h = some (Static.call ops h self args fn) := by
  cases fn with
  | object id =>
    rw [apply,effect,Static.call]
    cases ops.hooks.callable h id with
    | true => exact effect_of_implements (ok id self args) h
    | false => rfl
  | _ => rfl

def perform (fire : Handler S) (port : Port S) (ops : Ops S) :
    Action → Code (Heap S) Frame
  | .perform (.call fn self args) site k =>
    (apply fire ops fn self args).bind fun status => .done (Static.resume site k status)
  | a => Flow.TypedSequence.perform port ops a

theorem perform_effect (dispatch : Dispatches machine fire ops.hooks.call)
    (ok : Models port ops) (a : Action) (h : Heap S) :
    effect (perform fire port ops a) h = Static.perform ops h a := by
  cases a with
  | perform op site k =>
    cases op with
    | call fn self args =>
      rw [perform,sequence,apply_effect dispatch]
      rfl
    | _ => rw [← Flow.TypedSequence.perform_effect ok]; rfl
  | _ => rw [← Flow.TypedSequence.perform_effect ok]; rfl

def advance (fire : Handler S) (port : Port S) (ctx : Context) (ops : Ops S) (p : Frame) :
    Code (Heap S) Frame :=
  .read fun h => perform fire port ops (Static.action ctx ops h p)

theorem implements (dispatch : Dispatches machine fire ops.hooks.call)
    (ok : Models port ops) (ctx : Context) :
    Flow.TypedSequence.Implements (advance fire port ctx ops) (Static.tick ctx ops)
      (Static.run ctx ops) :=
  ⟨fun p h => perform_effect dispatch ok (Static.action ctx ops h p) h,
    fun _ _ => rfl,fun _ _ _ => rfl⟩

def run (fire : Handler S) (port : Port S) (ctx : Context) (ops : Ops S) (h : Heap S)
    (n : Nat) : Code Unit (Report S) :=
  isolate h (drive (advance fire port ctx ops) n .start)

theorem run_iff {h : Heap S} {out : End S}
    (dispatch : Dispatches machine fire ops.hooks.call) (ok : Models port ops) :
    Eventually (fun n => Trace (run fire port ctx ops h n) () (finish out) ()) ↔
      Static.Runs ctx ops h .start out := by
  have bound (n : Nat) : Trace (run fire port ctx ops h n) () (finish out) () ↔
      Static.run ctx ops n h .start = some out := by
    rw [run,finish,Trace,Flow.Linear.isolate_trace,and_iff_left rfl]
    exact bounded_iff (implements dispatch ok ctx)
  rw [eventual_iff bound]
  exact ⟨fun ⟨k,hit⟩ => Static.sound (hit k (Nat.le_refl _)),fun exec => exec.complete⟩

end JsProof.Test262.TypedSequencePlans
