import Test262ArraySortResizeLex
import Test262TypedSortResizeComparator
import Test262ArraySortBorrow

/-!
Every invocation is either the ordinary UTF-16 order or the parsed
odd-first callback. The stable comparison theorem quantifies over
all schedules. The actual writeback through ArraySort.script is shown
below, including absence of trailing deletions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedSortResize (Command Context Order Piece Script)
open TypedArrays.NatSort (Grade sort)
open TypedArrays.NatSort (Sorted)
open TypedSortResize (Writes)
open IteratorResizeEdit (memory)
open ArraySortBorrow (Captured ops request plan)

def callback : Order → Bool
  | .standard => false
  | .oddFirst => true

def grade : Order → Grade
  | .standard => rank
  | .oddFirst => Order.oddFirst.grade

def cmp (big : Bool) : Order → V → V → Option Int
  | .standard => byText
  | .oddFirst => Order.oddFirst.cmp big

def keys (how : Order) := TypedArrays.NatSort.key (grade how)

theorem ordered {xs : Packet} (small : ∀ x ∈ xs, x < 11) (big : Bool) (how : Order) :
    Sorted big (grade how) xs (sort (grade how) xs) (cmp big how) := by
  apply TypedArrays.NatSort.sorted
  · exact fun _ h => Nat.le_trans (Nat.le_of_lt (small _ h)) (by decide)
  · intro x hx y hy
    cases how
    · exact strings big (small x hx) (small y hy)
    · exact TypedSortResize.custom big (small x hx) (small y hy)

variable {r : Region} {e : Element} {le : Bool} {s t : Buffer} {b d : Block}
  {i : Nat} {xs ys : Packet}

def lift (big : Bool) (xs : Packet) := xs.map (scalar big)

theorem puts (put : Writes r e le i xs s b t d) :
    ArrayRange.Steps (IteratorResizeEdit.ops r (format e).big)
      (memory s) (ArraySort.puts owner i (lift (format e).big xs)) (.normal (),memory t) := by
  induction put with
  | done => exact .done
  | step input wrote _ ih =>
    have effect := wrote.indexed
    rw [input] at effect
    exact .more effect ih

theorem executes {how : Order}
    (start : Captured r e le s b (callback how) (keys how) xs)
    (valid : Sorted (format e).big (grade how) xs ys (cmp (format e).big how))
    (put : Writes r e le 0 ys s b t d) :
    ArraySort.Executes (ops r (format e).big (callback how) (keys how)) (memory s)
      (request (callback how)) (.normal (.object owner),memory t) xs.length := by
  have ord := valid.stable
  rw [TypedArrays.Order.InOrder,TypedArrays.NatSort.unpack,TypedArrays.NatSort.unpack] at ord
  refine ArraySort.Executes.ordered (out:=(.normal (),memory t)) start.prepared start.scanned ord ?_
  have size : (ys.map (scalar (format e).big)).length = xs.length := by
    rw [List.length_map,valid.same.length_eq]
  change ArrayRange.Steps _ _ (ArraySort.puts owner 0 _ ++ ArraySort.deletions owner
      (ys.map (scalar (format e).big)).length (xs.length-(ys.map (scalar (format e).big)).length)) _
  rw [size,Nat.sub_self]
  change ArrayRange.Steps _ _ (_ ++ []) _
  rw [List.append_nil]
  exact puts put
end JsProof.Test262.ArraySortResize
