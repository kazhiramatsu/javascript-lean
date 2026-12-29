import Test262TypedSortPlan
import Test262TypedSortStableCodec
import Test262TypedSortStableOrder

/-!
A successful sort uses exactly the given typed witness for all reads
and writes. Comparator.zero supplies the already-installed callable
argument and dispatch gate only. The order is always the proven grade
of this source callback, including on every equal-key pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrays.NatSort (Sorted)
open TypedColumn (Built witness)
open TypedSpan (Every every)
open TypedSort (Opens Reordered)
open SourceArray (ascending descending)

def Call (xs ys : List Nat) (e : Element) (f : Factory) (le : Bool) :=
  let input := xs.map cell
  let output := ys.map cell
  let req := ((TypedColumn.input true input).sample e).request
  let w := witness true input e f
  Opens .zero (req.layout e f) (req.capacity e) ∧
  w.id = TypedArrayStates.targetId ∧
  Sorted false grade xs ys cmp ∧
  ∃ s t, Built true input input e f le s ∧
    Reordered w le (TypedArrays.NatSort.key grade) input output s t ∧
    (∀ pick, DataViews.Admits pick t →
      TypedWith.Image (TypedSort.snap w le t pick) output) ∧
    TypedCtorNew.Dense output

theorem call {xs ys : List Nat} {e : Element} {f : Factory} {flags : Features}
    (small : Below xs) (limit : xs.length ≤ 128) (seen : Family.numeric.contains e = true)
    (off : flags.immutable = false) (selected : f ∈ TypedCtorNew.options true flags)
    (eq : TypedArrays.NatSort.sort grade xs = ys) (le : Bool) : Call xs ys e f le := by
  have input : TypedColumn.ready true (xs.map cell) e = true := by
    have short := Nat.le_trans limit (show 128 ≤ 4096 from by decide)
    have count : (xs.map cell).length ≤ 4096 := by rw [List.length_map];exact short
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true count,rfl⟩,
      decide_eq_true count⟩
  have order : Sorted false grade xs ys cmp := eq ▸ ordered small
  have normalizedInput := normalized seen small
  have normalizedOutput : TypedColumn.Normalized
      (witness true (xs.map cell) e f).view.element (ys.map cell) (ys.map cell) :=
    normalized seen (fun _ h => small _ (order.same.mem_iff.mp h))
  obtain ⟨s,built⟩ := TypedColumn.built (flags:=flags) input
    (TypedColumn.normalize_iff.mpr normalizedInput) (fun _ => off) selected le
  have keys : TypedSort.Named (xs.map cell).length := by
    rw [List.length_map]
    exact fun _ h => named (Nat.lt_of_lt_of_le h limit)
  have start := TypedSort.filled keys built.size (fun _ h => by cases h) built.writes
  obtain ⟨t,reordered⟩ := TypedSort.reorder start
    (show TypedArrays.Order.InOrder (TypedArrays.NatSort.key grade) (xs.map cell) (ys.map cell)
      from order.stable) normalizedOutput
  have fit := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp input).1 f
  have observed : (ys.map cell).length ≤ 4096 := by
    rw [List.length_map,order.same.length_eq]
    exact Nat.le_trans limit (by decide)
  exact ⟨TypedSort.opens .zero fit,rfl,order,s,t,built,reordered,
    reordered.returned.image,TypedCtorNew.dense _ observed⟩

structure Both (n : Nat) (out : List Nat) (e : Element) (f : Factory) (le : Bool) : Prop where
  presorted : Call (ascending n) (ascending n) e f le
  edited : SourceArray.Swaps (ascending n) (descending n)
  shuffled : Call (descending n) out e f le

theorem both {n : Nat} {f : Factory} {flags : Features} {e : Element}
    (small : 4*n ≤ 128) (off : flags.immutable = false)
    (selected : f ∈ TypedCtorNew.options true flags) (seen : Family.numeric.contains e = true)
    (le : Bool) : Both (4*n) (blocks n) e f le := by
  have low : Below (descending (4*n)) :=
    fun i h => Nat.lt_of_lt_of_le (SourceArray.below h) small
  have high : Below (ascending (4*n)) :=
    fun i h => low _ (List.mem_reverse.mp h)
  have len : (descending (4*n)).length ≤ 128 := by rw [SourceArray.length];exact small
  have rev : (ascending (4*n)).length ≤ 128 := by rw [ascending,List.length_reverse];exact len
  exact ⟨call high rev seen off selected (ordered_input _) le,
    SourceArray.reversed _,call low len seen off selected (reversed _) le⟩
end JsProof.Test262.TypedSortStable
