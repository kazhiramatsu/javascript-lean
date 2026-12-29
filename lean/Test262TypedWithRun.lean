import Test262TypedWithCast

/-!
Combine the effectful validation and conversion steps with ordered
reads, typed writes and a freshly allocated destination. Each exception
keeps the advanced heap and skips allocation of a result array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)

open TypedSearch (Data physical)
open TypedSameType (Independent)

open TypedArrays.Replacement (checked_iff)

inductive Completed (a : Snapshot) (m : Mode) (h : Memory) (c : Call) : Prop where
  | success :
    m ≠ .abrupt → c.result = some ys →
    Checked (machine m a.record.length) h c.offset c.value
      (.normal (.copy n k v),advance m h) →
    Copied a n k v ys → Completed a m h c
  | threw :
    m = .abrupt → c.result = none →
    Checked (machine m a.record.length) h c.offset c.value
      (.throwValue (.object h.nodes.length),advance m h) →
    h.node h.nodes.length = none →
    (advance m h).node h.nodes.length = some {prototype:=some 5} →
    (advance m h).extra = (1,.object 3,[])::h.extra →
    Completed a m h c

inductive Replayed (a : Snapshot) (m : Mode) : Memory → List Call → Prop where
  | done : Replayed a m h []
  | step : Completed a m h c → Replayed a m (advance m h) cs → Replayed a m h (c::cs)

variable {xs : Column} {a : Snapshot} {m : Mode} {h : Memory} {c : Call}

theorem completed (view : Image a xs) (small : xs.length ≤ 10)
    (free : Independent a.record xs.length)
    (member : a.record.view.element ∈ Family.numeric.elements true)
    (ok : answer m xs h c = true) : Completed a m h c := by
  unfold answer at ok
  cases run : plan (machine m (some xs.length)) h c.offset c.value with
  | none => rw [run] at ok;cases ok
  | some out =>
    rw [run] at ok
    have actual := checked_iff.mp run
    rw [← view.size] at actual
    cases out with
    | mk result last =>
      cases result with
      | typeError => cases ok
      | throwValue err =>
        change decide (m = .abrupt ∧ c.result = none ∧ err = .object h.nodes.length ∧
          last = advance m h) = true at ok
        obtain ⟨rfl,want,rfl,rfl⟩ := of_decide_eq_true ok
        obtain ⟨fresh,prototype,trace⟩ := myError h
        exact .threw rfl want actual fresh prototype trace
      | normal ready =>
        cases ready with
        | range => cases ok
        | copy n k v =>
          dsimp only at ok
          cases wanted : c.result with
          | none => rw [wanted] at ok;cases ok
          | some ys =>
            rw [wanted] at ok
            obtain ⟨info,converted⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨expected,rfl,rfl⟩ := of_decide_eq_true info
            have yes := (checked_all _ _).mp converted a.record.view.element member
            exact .success expected wanted actual (copied view small free (of_decide_eq_true yes))

theorem replayed {cs : List Call} (view : Image a xs) (small : xs.length ≤ 10)
    (free : Independent a.record xs.length)
    (member : a.record.view.element ∈ Family.numeric.elements true)
    (ok : schedule m xs h cs = true) : Replayed a m h cs := by
  induction cs generalizing h with
  | nil => exact .done
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (completed view small free member first) (ih rest)
end JsProof.Test262.TypedWith
