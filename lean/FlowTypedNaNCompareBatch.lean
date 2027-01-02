import FlowTypedNaNCompareActions
import FlowTypedNaNLoad
import FlowTypedNaNPair
import Test262TypedNaNCompareBatch

/-! Keep the control array's fresh address and the ordinary sample's
reused address distinct. Each row prepares a new control column. -/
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
open TypedNaNCompare (Passages placed)
open TypedColumnPlans (writes writes_iff)

def Control (m : Method) (e : Element) (f : Factory) (le : Bool)
    (u : Objects.DataViews.History) :=
  Trace (load m.via (column 3) (m.element e) (m.factory f) le) () (column 3,u) ()

structure Batch (m : Method) (e : Element) (f : Factory) (le : Bool) (i : Nat)
    (c d : Objects.DataViews.History) : Prop where
  source : ∃ u, Control m e f le u ∧ Sync (control m e f) (placed m e f i) le u c
  copied : Trace (writes (placed m e f i) le 0 (column 3)) [] (column 3) c
  stores : Trace (writes (sample m e f) le 0 (column m.width)) [] (column m.width) d
  action : Applied m e f le d

theorem batch_iff : Batch m e f le i c d ↔ Passages m e f le i c d := by
  constructor
  · intro ok
    obtain ⟨u,run,paired⟩ := ok.source
    exact ⟨⟨u,load_iff.mp run,sync_iff.mp paired⟩,writes_iff.mp ok.copied,
      writes_iff.mp ok.stores,applied_iff.mp ok.action⟩
  · intro ok
    obtain ⟨u,run,paired⟩ := ok.source
    exact ⟨⟨u,load_iff.mpr run,sync_iff.mpr paired⟩,writes_iff.mpr ok.copied,
      writes_iff.mpr ok.stores,applied_iff.mpr ok.action⟩

theorem defaults (batch : Batch m e f le i c d) :
    Admits Update.word c ∧ Admits Update.word d :=
  ⟨(writes_iff.mp batch.copied).admits,(writes_iff.mp batch.stores).admits⟩

end JsProof.Test262.NaNFlow.Comparison
