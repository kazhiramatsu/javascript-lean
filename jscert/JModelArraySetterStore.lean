import Test262Setter
import FlowClassSearchEffectsCall

/-! Resolve a captured binding before a setter is called. The note uses
the original receiver, even when the descriptor belongs to its parent.
A failed dispatch keeps the heap and returns an actual TypeError. -/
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

open Test262.SetterScripts (external resolve commit)
open SearchEffects (note bindName)
open Flow.OrdinaryAccess (Dispatcher Dispatches)

def dispatch (entries : Registry) : Dispatcher State Empty Empty :=
  fun id self args =>
  match resolve id entries, args with
  | some name, [x] => .read fun h =>
      if (SearchEffects.lookup h name).isSome then
        .write (note h id self) <| .read fun t => .write (bindName t name x) (.done (.normal .undef))
      else .done .typeError
  | _, _ => .done .typeError

theorem dispatched (entries id self args h) :
    effect (dispatch entries id self args) h = some (external entries id self args h) := by
  dsimp only [external,dispatch]
  cases resolve id entries with
  | none => cases args <;> rfl
  | some name =>
    cases args with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | cons => rfl
      | nil =>
        dsimp only
        rw [effect]
        cases (SearchEffects.lookup h name).isSome <;> rfl

theorem dispatches (entries) : Dispatches machine (dispatch entries) (external entries) := by
  intro id self args h out t
  rw [runs_iff,dispatched]

def attempt (entries : Registry) (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h => (Flow.OrdinaryAccess.set (dispatch entries) i k v (.object i) h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "setter assignment failed"

theorem attempted (entries i k v h) : effect (attempt entries i k v) h =
    (do let (.normal true,t) ← Objects.set (external entries) h i k v (.object i) h.nodes.length | none
        return t).map receipt := by
  rw [attempt,effect,sequence,effect_of_implements
    (Flow.OrdinaryAccess.set_iff (dispatches entries) i k v (.object i) h.nodes.length)]
  cases Objects.set (external entries) h i k v (.object i) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨(_|_)|_|_,_⟩ <;> rfl

end JsProof.JSCert.Registered.ArraySetterVM
