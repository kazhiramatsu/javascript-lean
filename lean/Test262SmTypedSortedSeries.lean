import Test262SmTypedSortedObserve

/-!
Loop prefixes keep the number of completed outer iterations and the exact number of inner assertion calls. Series.each recovers an entire typed execution for each visited length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n

inductive Series (down le : Bool) : Nat → Nat → Prop where
  | start : Series down le 0 0
  | call : Series down le n count → Row down n le s t → Series down le (n+1) (count+n)

theorem series {m : Nat} (short : m ≤ 256) (down le : Bool) :
    Series down le m (triangle m) := by
  induction m with
  | zero => exact .start
  | succ n ih =>
    obtain ⟨_,_,ok⟩ := row down short le
    exact .call (ih (Nat.le_of_succ_le short)) ok

theorem Series.count {count : Nat} (ok : Series down le m count) : count = triangle m := by
  induction ok with
  | start => rfl
  | call _ _ ih => rw [triangle,ih]

theorem Series.each {count : Nat} (ok : Series down le m count) (earlier : n < m) :
    ∃ s t, Row down n le s t := by
  induction ok with
  | start => cases earlier
  | call _ r ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ earlier) with eq|lt
    · cases eq;exact ⟨_,_,r⟩
    · exact ih lt

theorem total (a : Series false le 256 x) (b : Series true le 256 y) : x+y = 65280 := by
  rw [a.count,b.count]
  exact (show triangle 256 + triangle 256 = 65280 from by kernel_rfl)

end JsProof.Test262.SmTypedSorted
