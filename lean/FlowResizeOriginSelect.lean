import FlowResizeOriginCompared
import FlowResizeConversionRoute
import Test262TypedRABOriginBirth

/-! Decide the constructor path from the current witness. Test the
source length before testing element kind and content type. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOrigin
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (geometry target plan plan_iff)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open ForOf.Resize (scalar observed)
open TypedCtorCopy (readAt)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (Packet unpackCells)
open TypedRABOrigin (Cells)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {le : Bool} {r : Region} {s t : Buffer} {b u : Block}
  {h k : Bytes} {src w : Witness} {n i id : Nat} {xs : Cells} {ys : Packet}
open Objects.TypedArrays.Copy (Route)
open Flow.TypedTransfer (Cloned cloned_iff)
open ResizeConversion (Numeric)

def select (src : Witness) (d : Element) : Code Unit Route :=
  .read fun _ => match src.length with
    | none => .done .invalid
    | some n => if src.view.element = d then .done (.cloned n)
      else if big src.view.element = big d then .done (.converted n)
      else .done (.mismatch (n*d.bytes))

theorem select_iff {route : Route} : Trace (select src d) () route () ↔ plan src d = route := by
  rw [Trace,Flow.Linear.trace_iff,select,Flow.Linear.effect,plan]
  cases src.length with
  | none => rw [Flow.Linear.effect,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]
  | some n =>
    dsimp only
    by_cases same : src.view.element = d
    · rw [ite_eq_left same,ite_eq_left same,Flow.Linear.effect,Option.some.injEq,
        Prod.mk.injEq,and_iff_left rfl]
    · rw [ite_eq_right same,ite_eq_right same]
      by_cases content : big src.view.element = big d
      · rw [ite_eq_left content,ite_eq_left content,Flow.Linear.effect,Option.some.injEq,
          Prod.mk.injEq,and_iff_left rfl]
      · rw [ite_eq_right content,ite_eq_right content,Flow.Linear.effect,Option.some.injEq,
          Prod.mk.injEq,and_iff_left rfl]

def Constructed (src : Witness) (d : Element) (n id : Nat) (le : Bool) (h k : Bytes) :=
  (Trace (select src d) () (.cloned n) () ∧ Cloned src (target d n id) 0 n n h k) ∨
  (Trace (select src d) () (.converted n) () ∧ Numeric src (target d n id) le 0 0 n h k)

theorem constructed_iff :
    Constructed src d n id le h k ↔ TypedRABOrigin.Constructed src d n id le h k := by
  rw [Constructed,select_iff,select_iff,plan_iff,plan_iff,cloned_iff,ResizeConversion.start]
  constructor
  · exact fun h => h.elim (fun p => .identical p.1 p.2) (fun p => .different p.1 p.2)
  · intro h
    cases h with
    | identical route moved => exact .inl ⟨route,moved⟩
    | different route moved => exact .inr ⟨route,moved⟩

theorem transferred (ok : Constructed src d n id le h k) :
    ResizeConversion.Transfer src (target d n id) le 0 n n h k := by
  rcases ok with cloned | ⟨sel,run⟩
  · exact .inl cloned.2
  · cases plan_iff.mp (select_iff.mp sel) with
    | converted _ diff _ => exact .inr ⟨diff,run⟩

end JsProof.Test262.ResizeOrigin
