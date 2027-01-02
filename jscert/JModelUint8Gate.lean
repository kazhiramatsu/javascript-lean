import JModelUint8Fields
import FlowTypedViewValidation

/-!
The receiver brand and string argument are checked before any options
access. Factories do not inspect a target. Instance methods revalidate
the typed view using the heap after both options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8Gate
open Test262 Test262.Uint8Guard Objects
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
variable {S : Type} {s t : Heap S} {m : Uint8Guard.Method} {e : Uint8Guard.Realm S}
  {x input opts : Objects.Value} {r : Objects.Completion Uint8Guard.Ready}

def unitCell : Flow.Linear.Cell S Unit where
  get _ := ()
  put s _ := s
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def settle (e : Uint8Guard.Realm S) (m : Uint8Guard.Method) (x : Objects.Value) :
    Objects.Completion Config → Code (Heap S) (Objects.Completion Uint8Guard.Ready)
  | .typeError => .done .typeError
  | .throwValue v => .done (.throwValue v)
  | .normal c =>
    if m.factory then .done (.normal ⟨c,none⟩)
    else .read fun h =>
      (unitCell.embed (Flow.TypedValidation.enter e.slots (e.observe h) x)).bind fun
        | .normal view => .done (.normal ⟨c,some view⟩)
        | .throwValue v => .done (.throwValue v)
        | .typeError => .done .typeError

theorem settle_eq (a : Objects.Completion Config) (s : Heap S) :
    effect (settle e m x a) s = some (Uint8Guard.settle e m x s a,s) := by
  cases a with
  | normal c =>
    rw [settle,Uint8Guard.settle]
    cases m.factory with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide),effect,Flow.Linear.sequence,Flow.Linear.Cell.embedded]
      dsimp only [unitCell]
      rw [Flow.TypedValidation.effect_eq]
      cases TypedArrays.validate e.slots (e.observe s) x <;> rfl
  | _ => rfl

def prepare (e : Uint8Guard.Realm S) (m : Uint8Guard.Method) (x input opts : Objects.Value) :
    Code (Heap S) (Objects.Completion Uint8Guard.Ready) :=
  .read fun _ =>
    if accepts m e.slots x input then
      (Uint8Fields.options m e.call e.fuel opts).bind (settle e m x)
    else .done .typeError

theorem effect_eq (s : Heap S) :
    effect (prepare e m x input opts) s = Uint8Guard.prepare e m x input opts s := by
  rw [prepare,effect,Uint8Guard.prepare]
  cases accepts m e.slots x input with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,Uint8Fields.options_eq]
    cases Uint8Guard.options m e.call e.fuel opts s with
    | none => rfl
    | some pair =>
      obtain ⟨v,u⟩ := pair
      exact settle_eq v u

theorem exact_iff : Ends (prepare e m x input opts) s r t ↔
    Uint8Guard.prepare e m x input opts s = some (r,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq]

theorem prepared : Ends (prepare e m x input opts) s r t ↔
    Prepared e m x input opts s (r,t) :=
  exact_iff.trans (prepare_iff ..)

theorem rejected (no : accepts m e.slots x input = false) (s : Heap S) (opts : Objects.Value) :
    Ends (prepare e m x input opts) s .typeError s :=
  prepared.mpr (.rejected no)

end JsProof.JSCert.Registered.Uint8Gate
