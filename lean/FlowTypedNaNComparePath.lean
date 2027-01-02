import FlowTypedNaNCompareCounter
import FlowTypedNaNCompareBatch
import FlowTypedNaNCompareOverlay
import FlowTypedNaNCompareInspect

/-! Nondeterministic NaN representation is local to each row. The
successor must accept the actual pair of writes. The executable
overlays have a result for every pair, including the default choices. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow.Comparison
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCompare (Method control sample)
open TypedStaticStore (record layout)
open Objects.DataViews (Update)
open Objects.DataViews.Overlay (applyTo)
variable {m : Method} {c d : Objects.DataViews.History}
open TypedNaNCompare (Loop allocated)
open ByteConversions (atIndex)

inductive Path (m : Method) (e : Element) (f : Factory) (le : Bool) :
    Nat → Bytes → Prop where
  | stop {i : Nat} {s : Bytes} : i = count → Path m e f le i s
  | more {i : Nat} {s : Bytes} {c d : Objects.DataViews.History} :
      i < count → atIndex (column count) i = some nan → Batch m e f le i c d →
      (∀ cp sp, Admits cp c → Admits sp d → ∀ u t,
        Trace (install i cp c) s () u → Trace (overlay sp d) u () t →
        Observed m e f le i s u t) →
      (∀ cp sp, Admits cp c → Admits sp d → ∀ t, Trace (applyBoth i cp sp c d) s () t →
        Path m e f le (i+1) t) → Path m e f le i s

theorem path_iff : Path m e f le i s ↔ Loop m e f le i s := by
  constructor
  · intro path
    induction path with
    | stop eq => exact .done eq
    | more inside read batch all _ ih =>
      have allowed := defaults batch
      exact .nextRow inside read (batch_iff.mp batch) allowed.1 allowed.2
        (fun cp sp cpOK spOK => observed_iff.mp (all cp sp cpOK spOK _ _
          (installed_iff.mpr rfl) (overlay_iff.mpr rfl)))
        (fun cp sp cpOK spOK => ih cp sp cpOK spOK _ (apply_iff.mpr rfl))
  · intro loop
    induction loop with
    | done eq => exact .stop eq
    | nextRow inside read batch _ _ all _ ih =>
      refine .more inside read (batch_iff.mpr batch) ?_ ?_
      · intro cp sp cpOK spOK u t made wrote
        cases installed_iff.mp made
        cases overlay_iff.mp wrote
        exact observed_iff.mpr (all cp sp cpOK spOK)
      · intro cp sp cpOK spOK t run
        cases apply_iff.mp run
        exact ih cp sp cpOK spOK

end JsProof.Test262.NaNFlow.Comparison
