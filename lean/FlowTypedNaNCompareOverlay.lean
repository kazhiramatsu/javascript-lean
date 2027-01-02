import FlowLinearStore
import FlowDataViewEvents
import Test262TypedNaNCompareBatch

/-! Apply a history oldest first on an existing byte store. The
control batch is preceded by a fresh allocation. The sample batch
uses the resulting store without a second allocation. -/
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
open TypedNaNCompare (allocated idAt)
open Objects.DataViews.Fresh (allocate)
open Flow.Linear (store store_trace)
variable {cp sp : Encoding}

def overlay (pick : Encoding) : Objects.DataViews.History → Code Bytes Unit
  | [] => .done ()
  | u::rest => (overlay pick rest).bind fun _ =>
    .read fun mem => .write (u.span.write (pick u) mem) (.done ())

theorem overlay_store (s : Bytes) (cp : Encoding) (c : Objects.DataViews.History) :
    store (overlay cp c) s = some (applyTo s cp c) := by
  induction c with
  | nil => rfl
  | cons u rest ih =>
    rw [overlay,Flow.Linear.store_then,ih]
    rfl

theorem overlay_iff : Trace (overlay cp c) s () t ↔ applyTo s cp c = t := by
  rw [Trace,store_trace,overlay_store,Option.some.injEq]

def install (i : Nat) (cp : Encoding) (c : Objects.DataViews.History) : Code Bytes Unit :=
  .read fun mem => .write (allocate mem (idAt i)) (overlay cp c)

theorem installed_iff : Trace (install i cp c) s () t ↔ allocated s i cp c = t := by
  rw [Trace,store_trace,install,Flow.Linear.store_read,Flow.Linear.store_write,
    overlay_store,Option.some.injEq]
  rfl

def applyBoth (i : Nat) (cp sp : Encoding) (c d : Objects.DataViews.History) : Code Bytes Unit :=
  (install i cp c).bind fun _ => overlay sp d

theorem apply_iff : Trace (applyBoth i cp sp c d) s () t ↔
    TypedNaNCompare.next s i cp sp c d = t := by
  rw [Trace,store_trace,applyBoth,Flow.Linear.store_then,install,Flow.Linear.store_read,
    Flow.Linear.store_write,overlay_store]
  change store (overlay sp d) (allocated s i cp c) = some t ↔ _
  rw [overlay_store,Option.some.injEq]
  exact Iff.rfl

end JsProof.Test262.NaNFlow.Comparison
