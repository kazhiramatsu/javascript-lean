import Test262TypedSortResizeCells
import Test262IteratorLocateProbe

/-!
Evaluate MayNeedBigInt only after evaluating the arithmetical right-hand
side. Indexed writes preserve the backing length, which the loop tests on
each iteration. The writer uses a separate length-tracking view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.NatSort (Grade scalar)
open IteratorResizeCallback (emitted cells concrete projected)
open Resizable (Block)
open IteratorResizeEdit (pack unpackCells transfer Packet)

def descend (twice : Bool) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => seed twice i :: descend twice (i+1) n

def populate (twice : Bool) (s : Buffer) : Option Buffer := do
  guard (decide (s.size ≤ cap twice))
  writes full s 0 (descend twice 0 s.size)

theorem full_length (n : Nat) : full.length n = some n := by
  rw [Region.length,ite_eq_left (show full.endPos ≤ n from Nat.zero_le n)];rfl

inductive Seeded (twice : Bool) (e : Element) (le : Bool) :
    Nat → Buffer → Block → Buffer → Block → Prop where
  | exit : (full.record e b).length = some i → Seeded twice e le i s b s b
  | body : (full.record e b).length = some n → i < n →
      expression twice i = some (.ofNat (seed twice i)) →
      (∀ derived, IteratorLocate.helper e derived (seed twice i) =
        some (ForOf.Resize.conversion e (seed twice i))) →
      TypedRABBatch.Written full s e le b i (seed twice i) t d →
      Seeded twice e le (i+1) t d z last → Seeded twice e le i s b z last

variable {s t : Buffer} {b d : Block} {e : Element} {le twice : Bool}

theorem seed_loop {i n : Nat} (image : Image e le s b)
    (small : s.size ≤ cap twice) (len : s.size = i+n)
    (done : Writes full e le i (descend twice i n) s b t d) :
    Seeded twice e le i s b t d := by
  have size := (IteratorResize.measured (r:=full) image).trans (full_length _)
  induction n generalizing s b i with
  | zero =>
    rw [descend] at done
    cases done
    exact .exit (size.trans (congrArg some len))
  | succ n ih =>
    rw [descend] at done
    cases done with
    | step cast wrote later =>
      have lt : i < s.size := by rw [len];exact Nat.succ_le_succ (Nat.le_add_right _ _)
      refine .body size lt (expression_at (Nat.lt_of_lt_of_le lt small))
        (fun d => (IteratorLocate.helper_kind e d _).trans (congrArg some cast.symm)) wrote ?_
      apply ih wrote.stored
      · rw [wrote.size];exact small
      · rw [wrote.size,len,Nat.add_right_comm i 1 n,Nat.add_assoc]
      · exact later
      · exact (IteratorResize.measured wrote.stored).trans (full_length _)

theorem populated (image : Image e le s b) (ok : populate twice s = some t) :
    ∃ d, Seeded twice e le 0 s b t d ∧ Image e le t d := by
  obtain ⟨_,yes,ok⟩ := unpack ok
  obtain ⟨d,wrote,after⟩ := put image ok
  exact ⟨d,seed_loop image (of_decide_eq_true (guarded yes)) (Nat.zero_add _).symm wrote,after⟩
end JsProof.Test262.TypedSortResize
