import ObjectBufferOverlay
import Test262TypedNaNCompareInputs

/-!
Every lane in a dense write has a covering store. This avoids
conflating equal spans in distinct iterations. New writes do not
disturb a live control buffer at another identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open TypedArraySetup (factories)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes Update)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column Cases visits nan_at)
open DataViews.Overlay (applyTo covered away)
open TypedArrayIndex (region)

variable {w : Witness} {le : Bool} {i j n : Nat} {xs ys : Column}
  {prior log : History} {y : Datum} {pick : Encoding}

theorem covers (written : Writes w le i xs ys prior log) (atJ : atIndex ys j = some y) :
    ∃ u ∈ log, u.span = region w le (i+j) := by
  induction written generalizing j with
  | nil => cases atJ
  | @cons x d n flag z i xs ys prior log _ _ _ rest ih =>
    cases j with
    | zero => exact ⟨_,rest.extends (.head _),rfl⟩
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih atJ

theorem foreign (written : Writes w le i xs ys prior log) (others : ∀ u ∈ prior, u.span.buffer = w.view.buffer) :
    ∀ u ∈ log, u.span.buffer = w.view.buffer := by
  induction written with
  | nil => exact others
  | cons _ _ _ _ ih =>
    apply ih
    intro u m
    cases m with
    | head => rfl
    | tail _ h => exact others u h

theorem saved (written : Writes w le 0 xs ys [] log) {b : ObjectId}
    (other : b ≠ w.view.buffer) (before : Bytes) (pick : Encoding) (i : Nat) :
    applyTo before pick log b i = before b i := by
  apply away
  intro u m
  rw [foreign written (fun _ no => by cases no) _ m]
  exact other

theorem fromMemory (written : Writes w le 0 xs ys [] log)
    (ok : Admits pick log) (atJ : atIndex ys j = some y) (before : Bytes) :
    (Snapshot.mk w le (applyTo before pick log)).value j = .primitive y := by
  have byReplay := written.read ok atJ
  obtain ⟨u,seen,span⟩ := covers written atJ
  rw [Nat.zero_add] at byReplay span
  refine Eq.trans ?_ byReplay
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  intro i fit
  have h := covered before pick seen i
  rw [span] at h
  exact h fit

theorem inspectedAfter (size : w.length = some n) (small : n ≤ 10)
    (written : Writes w le 0 (column n) (column n) [] log)
    (ok : Admits pick log) (before : Bytes) {after : Bytes}
    (same : ∀ i, after w.view.buffer i = applyTo before pick log w.view.buffer i) :
    Tested w le after n := by
  apply inspected size small
  intro i hit
  refine Eq.trans ?_ (fromMemory written ok (nan_at hit) before)
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  exact fun _ _ => same _
end JsProof.Test262.TypedNaNCompare
