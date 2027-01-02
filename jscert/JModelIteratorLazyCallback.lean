import JModelIteratorLazyRecord

/-!
The callback receives the yielded value and current counter. Only a successful filter or map advances that counter immediately. The live inner iterator of flatMap delays the advance until exhaustion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorLaziness
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.Helper (Cursor Closure Point Event Yielded action failure)
open Iteration (Move)
open IteratorReturn (close close_eq)
open IteratorConversion (V)
variable {S : Type} {f : Closure S} {c : Cursor} {p : Point} {h u : Heap S} {e : Event}

def callback (f : Closure S) (c : Cursor) (fn : ObjectId) (v : V) : Code (Heap S) Event :=
  (emit (f.hooks.call fn .undef [v,.primitive (.number (.ofNat c.index))])).bind fun
    | .typeError => unwind f c .typeError
    | .throwValue e => unwind f c (.throwValue e)
    | .normal w =>
      match c.op with
      | .map _ => .done (.endAt c.advance (.normal (some ⟨w,none⟩)))
      | .filter _ =>
        if Objects.Properties.truthy w then .done (.endAt c.advance (.normal (some ⟨v,none⟩)))
        else .done (.more ⟨c.advance,none⟩)
      | .flatMap _ => flatten f c w
      | _ => .blocked "unexpected callback for limit helper"

theorem callback_eq (f : Closure S) (c : Cursor) (fn : ObjectId) (v : V) (h : Heap S) :
    effect (callback f c fn v) h = Iteration.Helper.callback f h c fn v := by
  rw [callback,sequence,emit_effect,Iteration.Helper.callback,← Iteration.Helper.callUser]
  cases Iteration.Helper.callUser f h fn v c.index with
  | mk exit t =>
    cases exit with
    | normal w =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases c.op with
      | map => rfl
      | filter =>
        dsimp only
        split <;> rfl
      | flatMap => exact flatten_eq _ _ _ _
      | _ => rfl
    | _ => exact unwind_eq _ _ _ _

def accept (f : Closure S) (c : Cursor) (v : V) : Code (Heap S) Event :=
  match c.op with
  | .drop (.finite 0) => .done (.endAt c (.normal (some ⟨v,none⟩)))
  | .drop (.finite (k+1)) => .done (.more ⟨{c with op := .drop (.finite k)},none⟩)
  | .drop .unbounded => .done (.more ⟨c,none⟩)
  | .take (.finite 0) => .blocked "zero limit must close before reading"
  | .take (.finite (k+1)) => .done (.endAt {c with op := .take (.finite k)} (.normal (some ⟨v,none⟩)))
  | .take .unbounded => .done (.endAt c (.normal (some ⟨v,none⟩)))
  | .map fn | .filter fn | .flatMap fn => callback f c fn v

theorem accept_eq (f : Closure S) (c : Cursor) (v : V) (h : Heap S) :
    effect (accept f c v) h = Iteration.Helper.accept f h c v := by
  rw [accept,Iteration.Helper.accept]
  cases c.op with
  | drop k | take k =>
    cases k with
    | finite n => cases n <;> rfl
    | unbounded => rfl
  | _ => exact callback_eq _ _ _ _ _

end JsProof.JSCert.Registered.IteratorLaziness
