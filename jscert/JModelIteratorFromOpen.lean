import JModelIteratorCollect
import ObjectIteratorFrom

/-!
The original receiver is retained for Get and Call, including string primitives. An object with a nullish method is already its own iterator candidate. Primitive strings do not have this fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConversion
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
abbrev V := Objects.Value
variable {S : Type}

def get (ops : Hooks S) (base : ObjectId) (k : Key) (receiver : V) :
    Code (Heap S) (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch ops.call)
    base k receiver h.nodes.length

theorem get_eq (ops : Hooks S) (base : ObjectId) (k : Key) (receiver : V) (h : Heap S) :
    effect (get ops base k receiver) h =
      Objects.get ops.call h base k receiver h.nodes.length := by
  rw [get,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches ops.call) base k receiver h.nodes.length) h

def callMethod (ops : Hooks S) (self : V) (f : ObjectId) :
    Code (Heap S) (Objects.Completion ObjectId) :=
  .read fun h =>
    if ops.callable h f then
      (emit (ops.call f self [])).bind fun
        | .normal (.object i) => .done (.normal i)
        | .normal _ | .typeError => .done .typeError
        | .throwValue e => .done (.throwValue e)
    else .done .typeError

theorem call_eq (ops : Hooks S) (self : V) (f : ObjectId) (h : Heap S) :
    effect (callMethod ops self f) h = some (if ops.callable h f then
      Iteration.requireObject (ops.call f self [] h) else (.typeError,h)) := by
  rw [callMethod,effect]
  cases ops.callable h f with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,sequence,emit_effect]
    cases ops.call f self [] h with
    | mk r t => cases r with
      | normal v => cases v <;> rfl
      | _ => rfl

def resolve (ops : Hooks S) (self : V) (fallback : Option ObjectId) :
    Objects.Completion V → Code (Heap S) (Objects.Completion ObjectId)
  | .normal (.primitive .undef) | .normal (.primitive .null) =>
    match fallback with
    | some i => .done (.normal i)
    | none => .done .typeError
  | .normal (.object f) => callMethod ops self f
  | .normal _ | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem object_eq (ops : Hooks S) (i : ObjectId) (r : Objects.Completion V) (h : Heap S) :
    effect (resolve ops (.object i) (some i) r) h = some (Iteration.openMethod ops i (r,h)) := by
  cases r with
  | normal v =>
    cases v with
    | object f =>
      change effect (callMethod ops (.object i) f) h = _
      rw [call_eq]
      cases e : ops.callable h f <;>
        dsimp only [Iteration.openMethod,Keyed.Constructor.call] <;> rw [e] <;> rfl
    | primitive p => cases p <;> rfl
    | _ => rfl
  | _ => rfl

theorem string_eq (ops : Hooks S) (s : Values.Text) (r : Objects.Completion V) (h : Heap S) :
    effect (resolve ops (.primitive (.text s)) none r) h =
      some (Iteration.From.textMethod ops s (r,h)) := by
  cases r with
  | normal v =>
    cases v with
    | object f => exact call_eq ops (.primitive (.text s)) f h
    | primitive p => cases p <;> rfl
    | _ => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorConversion
