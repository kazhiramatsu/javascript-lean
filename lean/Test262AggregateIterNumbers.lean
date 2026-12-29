import Test262AggregateIterPublish
import NumberPrecision

/-!
Binary64 natural embeddings are exact throughout the successful counter domain. The parser reads only safe integer literals. The comparison callback has no explicit return and contributes undefined independently of any pushed values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

theorem count_number {i : Nat} (small : i ≤ Arrays.maxLength) :
    (Number.ofNat i).finiteUnits = some (false,i*2^1074) ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,i*2^1074 + 2^1074) := by
  have safe : i+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ small) (by decide)
  refine ⟨Number.natural_exact (Nat.le_trans (Nat.le_succ _) safe),?_⟩
  rw [Number.natural_exact safe,Nat.succ_mul]

theorem count_equal {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    (Number.ofNat a).strictEqual (Number.ofNat b) = true ↔ a = b :=
  (Number.strict_int_iff (a:=Int.ofNat a) (b:=Int.ofNat b) ha hb).trans Int.ofNat_inj

structure Reading where
  n : Nat
  count : Nat
  values : List Nat
  deriving Lean.ToExpr, Repr

def Reading.ok (r : Reading) :=
  decide (r.n ≤ Arrays.maxLength ∧ r.n+1 = r.count ∧ logged 0 r.n = r.values)

def Reading.Observed (r : Reading) :=
  r.n ≤ Arrays.maxLength ∧
  ∃ t, Counted r.n t ∧ t.extra.count = r.count ∧ t.extra.values = r.values

theorem reading_iff (r : Reading) : r.ok = true ↔ r.Observed := by
  rw [Reading.ok,decide_eq_true_eq,Reading.Observed]
  constructor
  · rintro ⟨bound,count,values⟩
    obtain ⟨t,ran⟩ := counted_all _ bound
    exact ⟨bound,t,ran,ran.count.trans count,ran.entries.trans values⟩
  · rintro ⟨bound,t,ran,count,values⟩
    exact ⟨bound,ran.count.symm.trans count,ran.entries.symm.trans values⟩

end JsProof.Test262.AggregateIter
