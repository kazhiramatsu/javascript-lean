import Test262TypedSortAdjustSchedule

/-!
The resize may affect observable properties of the sort target.
Keep the host order premise separate from the arithmetic: on growth,
require the ordinary numeric occurrence order; on shrinkage, allow
any permutation of the four collected items. No literal expected
assertion appears in either condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedArrays.Order (InOrder)
open TypedArrays.NatSort (key_at)
open ArraySearch (limit)

def Compatible (n : Nat) (big : Bool) (ys : Packet) :=
  ys.Perm source ∧ (n = 6 → InOrder (TypedArrays.NatSort.key grade)
    (source.map (datum big)) (ys.map (datum big)))

theorem compatible (n : Nat) (big : Bool) : Compatible n big rising :=
  ⟨(sorted big).same,fun _ => (sorted big).stable⟩

theorem distinct {xs ys : Packet} (big : Bool) (a : ∀ x ∈ xs, x ≤ limit)
    (b : ∀ y ∈ ys, y ≤ limit) (same : xs.map (datum big) = ys.map (datum big)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      obtain ⟨eq,rest⟩ := List.cons.inj same
      have value : scalar big x = scalar big y := congrArg Objects.Value.primitive eq
      have keys := key_at grade big (a x (.head _))
      rw [value,key_at grade big (b y (.head _))] at keys
      have ex : y = x := Int.ofNat.inj (ArraySort.SortKey.numeric.inj (Option.some.inj keys))
      have tail := ih (fun _ h => a _ (.tail _ h)) (fun _ h => b _ (.tail _ h)) rest
      rw [ex,tail]

theorem ordered {big : Bool} {ys : Packet} (ok : Compatible 6 big ys) : ys = rising := by
  have bound : ∀ x ∈ source, x ≤ limit :=
    fun _ h => Nat.le_trans (Nat.le_of_lt (small h)) (by decide)
  exact distinct big (fun _ h => bound _ (ok.1.mem_iff.mp h))
    (fun _ h => bound _ ((sorted big).same.mem_iff.mp h)) ((sorted big).unique _ (ok.2 rfl))
end JsProof.Test262.TypedSortAdjust
