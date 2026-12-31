import Test262TypedSortPlan
import ObjectTypedSortSchedule
import Test262SmTypedDetachInput
import Test262TypedCtorCopyRun

/-!
One realm sorts the foreign receiver, then builds an independent expected Int32Array in its own realm. Keep the two memory histories separate for every admissible encoding. Compare both lengths and both indexed reads with SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBridge
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open SmTypedInput (prepare Prepared layout width)
open TypedSort (Filled Reordered Completes Opens snap)
open TypedArrays.Order (order InOrder Query Allowed)
open TypedColumn (Built witness)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedWith (Image fetches)

def w (xs : Column) := witness false xs .int32 .passthrough
def k := TypedSort.Comparator.keyer .int32 .omitted
def built (xs : Column) := Built false xs xs .int32 .passthrough

def Exact (xs : Column) := xs.length ≤ 10 ∧ Prepared .int32 xs xs

def exactColumn (xs : Column) := decide (xs.length ≤ 10) &&
  decide (prepare .int32 xs = some xs)

theorem exact_iff : exactColumn xs = true ↔ Exact xs := by
  rw [exactColumn,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,SmTypedInput.prepare_iff]
  rfl

theorem populate {xs le s} (admit : Exact xs) (prior : built xs le s) :
    Filled (w xs) le s xs :=
  TypedSort.filled (TypedSort.named admit.1) prior.size (fun _ e => by cases e) prior.writes

def Reads (actual expected : TypedArrayIndex.Snapshot) (ys : Column) :=
  actual.record.length = some ys.length ∧ expected.record.length = some ys.length ∧
  ∀ i d, atIndex ys i = some d →
    fetches expected i d ∧ fetches actual i d ∧ Harness.same d d = true

theorem read_all {actual expected ys} (a : Image actual ys) (b : Image expected ys) :
    Reads actual expected ys :=
  ⟨a.size,b.size,fun i d elem => ⟨b.cells i d elem,a.cells i d elem,(Harness.same_iff ..).mpr rfl⟩⟩

structure Matched (xs ys : Column) (le : Bool) (s t u : History) : Prop where
  foreign : built xs le s
  self : Completes (w xs) le .omitted xs ys s t (.normal target)
  domestic : built ys le u
  width : TypedCtorCopy.LengthRead .int32 ys.length
  actual : Admits Update.word t
  expected : Admits Update.word u
  reads : ∀ a b, Admits a t → Admits b u →
    Reads (snap (w xs) le t a) (snap (w ys) le u b) ys

theorem matched {xs ys} (a : Exact xs) (b : Exact ys) (sorted : InOrder k xs ys) (le : Bool) :
    ∃ s t u, Matched xs ys le s t u := by
  obtain ⟨s,input⟩ := a.2.writes le
  obtain ⟨u,ideal⟩ := b.2.writes le
  obtain ⟨t,run⟩ := TypedSort.reorder (populate a input) sorted ideal.normalized
  have endRead := populate b ideal
  exact ⟨s,t,u,input,.self run,ideal,TypedCtorCopy.measured _ _,run.admissible,
    ideal.admits,fun _ _ pa pb => read_all (run.returned.image _ pa) (endRead.image _ pb)⟩

theorem canonical_result {xs ys le s t u} (ok : Matched xs ys le s t u) :
    order k xs = some ys := TypedArrays.Order.order_iff.mpr ok.self.identity.2.permutation

theorem compared_after_any_sort {xs ys le s t u z out last}
    (ok : Matched xs ys le s t u)
    (other : Completes (w xs) le .omitted xs z s last out) :
    out = .normal target ∧ z = ys :=
  ⟨other.identity.1,other.identity.2.stable ok.self.identity.2⟩

end JsProof.Test262.SmTypedBridge
