import Test262SmTypedOffsetDense
import ObjectTypedSortSchedule

/-!
A permutation of equal positive zeros has just one possible element list. The dense index certificate supports actual Get and Set for each of the 1024 cells. Calling the default Number comparator never calls a fallback value conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedDense
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open TypedArrays.Species (big)
open SmTypedSeries (cell)
open DataViews (Bytes zeros Span Stores)
open TypedArrayResize (format)
open TypedArrayIndex (converted)
open TypedSort (Filled Named Reordered snap Completes)


open TypedArrays.Order (key Eligible InOrder Allowed Query Access compareAll)

theorem uniform {xs : Column} (same : ∀ x ∈ xs, x = cell 0) : xs = blank xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x::xs = blank (xs.length+1)
    rw [blank,List.replicate_succ]
    rw [same _ (.head _)]
    exact congrArg (List.cons _) (ih (fun _ h => same _ (.tail _ h)))

theorem primitive {xs : Column} :
    Objects.Value.primitive x ∈ xs.map Objects.Value.primitive ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | cons a xs ih =>
    rw [List.map_cons,List.mem_cons,List.mem_cons,ih]
    exact ⟨fun h => h.imp_left Objects.Value.primitive.inj,
      fun h => h.imp_left (congrArg Objects.Value.primitive)⟩

theorem preserved (order : InOrder k (blank n) ys) : ys = blank n := by
  have len := order.length.trans (size n)
  rw [← len]
  apply uniform
  intro x mem
  have hit := (ArraySort.Ordered.perm order).mem_iff.mp (primitive.mpr mem)
  exact (List.mem_replicate.mp (primitive.mp hit)).2

theorem unchanged (ok : Numeric e) (n : Nat) :
    InOrder (TypedSort.Comparator.omitted.keyer e) (blank n) (blank n) := by
  have elig : Eligible (TypedSort.Comparator.omitted.keyer e) (blank n) := by
    intro x mem
    change ∃ r, TypedArrays.Order.key (big e) (.primitive x) = some r
    rw [(List.mem_replicate.mp mem).2,ok.number]
    exact ⟨_,rfl⟩
  obtain ⟨ys,h,_⟩ := TypedArrays.Order.total elig
  have order := TypedArrays.Order.order_iff.mp h
  rw [preserved order] at order
  exact order

variable {w : Witness} {s t : History} {le : Bool}

def Completed (w : Witness) (n : Nat) (le : Bool) (s t : History) :=
  Completes w le .omitted (blank n) (blank n) s t (.normal (.object w.id))

theorem sorted (ok : Numeric w.view.element) (input : Filled w le s (blank n)) :
    ∃ t, Completed w n le s t := by
  obtain ⟨t,result⟩ := TypedSort.reorder input (unchanged ok n) (normal ok)
  exact ⟨t,.self result⟩

theorem Completed.reads (ok : Completed w n le s t) : Filled w le t (blank n) :=
  (Completes.identity ok).2.returned

theorem Completed.pure (ok : Completed w n le s t) {qs : List Query}
    (admitted : Allowed (blank n) qs) : ∃ answers, ∀ (S : Type) (f : Access S) (seed : S),
      compareAll (TypedSort.Comparator.omitted.keyer w.view.element) f seed qs = some (answers,seed) :=
  TypedArrays.Order.schedule (Completes.identity ok).2.permutation admitted

end JsProof.Test262.SmTypedDense
