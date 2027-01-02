import FlowTypedArrayVisitsTable
import Test262TypedNaNCopyInputs

/-! Keep the floating-element roster, including the optional Float16,
and execute one mandatory operation from each trial inside both loops.
The full trial relation quantifies over byte orders and NaN encodings. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedArrayFamily (visits_iff)
open TypedNaNCopy (Cases)
open TypedArrayVisits (table expected table_iff)
variable {fs : List Factory} {test goal : Element → Factory → Prop}
  {op : Factory → Element → Code Unit Unit}

def Rows (test : Element → Factory → Prop) (op : Factory → Element → Code Unit Unit)
    (half : Bool) (fs : List Factory) :=
  Trace (table op (floats half) fs) () (expected (floats half) fs) () ∧
    ∀ f ∈ fs, ∀ e ∈ floats half, test e f

theorem cases_iff : Cases test half fs ↔ ∀ f ∈ fs, ∀ e ∈ floats half, test e f := by
  induction fs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => .done⟩
  | cons f fs ih =>
    constructor
    · rintro visits g inside e kind
      cases visits with
      | next row tail =>
        cases inside with
        | head => exact visits_iff.mp row e kind
        | tail _ mem => exact ih.mp tail _ mem e kind
    · intro all
      exact .next (visits_iff.mpr (all f (.head _)))
        (ih.mpr fun g mem => all g (.tail _ mem))

theorem rows_iff (exactly : ∀ e f, test e f ↔ goal e f)
    (run : ∀ e f, test e f → Trace (op f e) () () ()) :
    Rows test op half fs ↔ Cases goal half fs := by
  rw [cases_iff]
  constructor
  · exact fun h f m e k => (exactly e f).mp (h.2 f m e k)
  · intro all
    have each := fun f m e k => (exactly e f).mpr (all f m e k)
    exact ⟨(table_iff (step:=op) (good:=fun f e => Trace (op f e) () () ()) fun _ _ => Iff.rfl).mpr
      ⟨rfl, fun f m => visits_iff.mpr fun e k => run e f (each f m e k)⟩,each⟩

end JsProof.Test262.NaNFlow
