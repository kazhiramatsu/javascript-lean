import JModelArraySetterFormula

/-! Frame resolution and early returns in the callback language.
A normal fall-through remains distinct from an explicit return of
undefined until the frame is closed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open CallbackScripts (Action Return Body)
open SearchEffects.HookFlow (update update_effect erase erase_effect)
open Flow.Linear.Gate (allow found)

def edit (f : Frame) : Action → Code Unit
  | .assign name expr => .read fun h => insist (f.outer h name) <|
      (formula f expr).bind fun v => .read fun t =>
        .write (SearchEffects.bindName t name v) (.done ())
  | .increment name => .read fun h => insist (f.outer h name) <|
      (SearchEffects.HookFlow.action (.increment name)).bind fun
        | .normal () => .done ()
        | _ => .blocked "invalid increment"
  | .write name key expr => .read fun h => fetch (f.reference h name key) fun ref =>
      (formula f expr).bind (update ref.1 ref.2)
  | .remove name key => .read fun h => fetch (f.reference h name key) fun ref =>
      erase ref.1 ref.2

theorem edit_effect (f a h) : effect (edit f a) h = (Action.eval f h a).map receipt := by
  cases a with
  | assign name expr =>
    rw [edit,effect,Action.eval]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (formula_effect f expr h)
    intros
    rfl
  | increment name =>
    rw [edit,effect,Action.eval]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (SearchEffects.HookFlow.action_effect (.increment name) h)
    intro out t
    cases out <;> rfl
  | write name key expr =>
    rw [edit,effect,Action.eval]
    apply found
    rintro ⟨id,k⟩
    apply Flow.Linear.Gate.value (formula_effect f expr h)
    exact update_effect id k
  | remove =>
    rw [edit,effect,Action.eval]
    apply found
    rintro ⟨id,k⟩
    exact erase_effect id k h

def edits (f : Frame) : List Action → Code Unit
  | [] => .done ()
  | a::tail => (edit f a).bind fun _ => edits f tail

theorem edits_effect (f xs h) :
    effect (edits f xs) h = (CallbackScripts.effects f h xs).map receipt := by
  induction xs generalizing h with
  | nil => rfl
  | cons a tail ih =>
    rw [edits,sequence,edit_effect,CallbackScripts.effects]
    cases a.eval f h with
    | none => rfl
    | some t => exact ih t

def finish (f : Frame) : Return → ResultCode V
  | .empty => .done (.normal .undef)
  | .fail reason => SearchEffects.HookFlow.raise reason
  | .value expr => (formula f expr).bind fun v => .done (.normal v)

theorem finish_effect (f x h) : effect (finish f x) h = Return.eval f h x := by
  cases x with
  | value expr =>
    rw [finish,Return.eval]
    apply receiving (formula_effect f expr h)
    intros
    rfl
  | _ => rfl

def block (f : Frame) : Body → Code CallbackScripts.Flow
  | .actions xs => (edits f xs).bind fun _ => .done none
  | .finish e => (finish f e).bind fun out => .done (some out)
  | .branch test yes no => (formula f test).bind fun v =>
      if truth v then block f yes else block f no
  | .seq first tail => (block f first).bind fun
    | none => block f tail
    | some out => .done (some out)

theorem block_effect (f b h) : effect (block f b) h = Body.eval f h b := by
  induction b generalizing h with
  | actions xs =>
    rw [block,sequence,edits_effect,Body.eval]
    cases CallbackScripts.effects f h xs <;> rfl
  | finish e =>
    rw [block,sequence,finish_effect,Body.eval]
    cases e.eval f h <;> rfl
  | branch test yes no left right =>
    rw [block,Body.eval]
    apply receiving (formula_effect f test h)
    intro x t
    dsimp only
    cases truth x
    · exact right t
    · exact left t
  | seq first tail left right =>
    rw [block,Body.eval]
    apply receiving (left h)
    intro flow t
    cases flow
    · exact right t
    · rfl

end JsProof.JSCert.Registered.ArraySetterVM
