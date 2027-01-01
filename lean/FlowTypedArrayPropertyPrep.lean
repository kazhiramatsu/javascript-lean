import FlowTypedArrayPropertyOperand
import FlowSeries

/-!
The setup sequence carries its entire allocation and binding store
across cuts. Initializers and SameValue assertions use the same
operand plans as the final descriptor request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}


def prepare : Setup → Code Store Unit
  | .bind name init =>
      (TypedArrayBrandComposition.statement (.bind name init)).bind fun event =>
        match event with
        | none => .done ()
        | some _ => .blocked "unexpected setup assertion"
  | .same actual expected => (operand actual).bind fun x => (operand expected).bind fun y =>
      insist (Properties.same x y) (.done ())

theorem prepare_eq (s : Setup) (h : Store) :
    store (prepare s) h = s.next h := by
  cases s with
  | bind name init =>
    rw [prepare,store_bind,TypedArrayBrandComposition.statement_eq,Setup.next]
    cases TypedArrayBrands.step h (.bind name init) with
    | none => rfl
    | some pair => obtain ⟨event,t⟩ := pair; cases event <;> rfl
  | same actual expected =>
    rw [prepare,store_bind,operand_eq,Setup.next]
    cases actual.eval h with
    | none => rfl
    | some x =>
      dsimp only [Bind.bind,pure,Option.bind]
      rw [store_bind,operand_eq]
      cases expected.eval h with
      | none => rfl
      | some y =>
        dsimp only [Bind.bind,pure,Option.bind]
        cases Properties.same x y <;> rfl

def prelude := Flow.Series.compile prepare

theorem prelude_eq (steps : List Setup) (h : Store) :
    store (prelude steps) h = setup h steps := by
  induction steps generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change store ((prepare x).bind fun _ => prelude xs) h = _
    rw [store_then,prepare_eq,setup]
    cases x.next h with
    | none => rfl
    | some r => exact ih r

theorem prepared : Trace (prelude xs) h () t ↔ Prepared h xs t := by
  rw [Trace,store_trace,prelude_eq,setup_iff]

theorem append :
    Trace (prelude (xs ++ ys)) h () t ↔
    ∃ r, Trace (prelude xs) h () r ∧ Trace (prelude ys) r () t :=
  Flow.Series.trace_append

end JsProof.Test262.TypedArrayPropertyComposition
