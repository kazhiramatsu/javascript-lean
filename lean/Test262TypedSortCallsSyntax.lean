import Test262TypedCallbackSyntax
import ObjectTypedSortAbort

/-!
An observable comparison count requires an extra host premise. The
callback that logs its arguments must not overflow Array length. None
of the programs constrain which two collected values are compared.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
structure Test where
  slot : Nat
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Mode where
  | stop (count : Nat)
  | save (x y : Test)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  input : Column
  mode : Mode
  deriving Repr, Lean.ToExpr

def Test.accepts (check : Test) (d : Datum) :=
  decide (check.slot < 2 ∧ check.expected = d)

def Mode.requirement (qs : List Query) : Mode → Prop
  | .stop _ => qs ≠ []
  | .save .. => qs ≠ [] ∧ qs.length ≤ Arrays.maxLength

def Admitted (p : Program) (qs : List Query) :=
  Allowed p.input qs ∧ p.mode.requirement qs

def Mode.verify (xs : Column) : Mode → Bool
  | .stop n => decide (n = 1)
  | .save x y => xs.all fun d => x.accepts d && y.accepts d

theorem excludes_empty (p : Program) : ¬ Admitted p [] := by
  intro h
  have cond := h.2
  cases eq : p.mode with
  | stop => rw [eq] at cond;exact cond rfl
  | save => rw [eq] at cond;exact cond.1 rfl

theorem possible (p : Program) (nonempty : p.input ≠ []) : ∃ qs, Admitted p qs := by
  cases eq : p.input with
  | nil => exact False.elim (nonempty eq)
  | cons d ds =>
    refine ⟨[(.primitive d,.primitive d)],?_,?_⟩
    · rw [eq];intro q h
      cases h with
      | head => exact ⟨.head _,.head _⟩
      | tail _ absent => cases absent
    · cases p.mode with
      | stop => intro bad;cases bad
      | save => exact ⟨(by intro bad;cases bad),show 1 ≤ Arrays.maxLength from by decide⟩
end JsProof.Test262.TypedSortCalls
