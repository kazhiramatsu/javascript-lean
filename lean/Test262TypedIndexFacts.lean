import Test262TypedArrayIndexKey
import Test262ByteConversionBig

/-! Larger finite index certificates for dense methods. Each block certifies
the UTF-16 key, canonical numeric route, exact binary64 index and its sign. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedIndices.Scalar

open Values Objects

/-- Kept definitionally equal to TypedSearch.checkedKey. This layer
imports only the primitive conversions rather than the full constructor. -/
def checkedKey (i : Nat) :=
  let n := Number.ofNat i
  decide (TypedArrayIndex.route (Assign.indexKey i) = some (.numeric n) ∧
    ByteConversions.integer (.number n) = some (.ofNat i) ∧ n ≠ .negZero)

def table (base : Nat) : Nat → Bool
  | 0 => true
  | count+1 => table base count && checkedKey (base+count)

theorem certified {base count i : Nat} (ok : table base count = true)
    (lo : base ≤ i) (hi : i < base+count) : checkedKey i = true := by
  induction count with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    obtain ⟨prior,final⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | less
    · rw [eq];exact final
    · exact ih prior less

/-- Check each key in its own kernel declaration. The table combines
already discharged equalities without reducing any numeric conversions. -/
theorem step {base count : Nat}
    (prior : table base count = true)
    (one : checkedKey (base + count) = true) :
    table base (count+1) = true :=
  Bool.and_eq_true_iff.mpr ⟨prior, one⟩

private theorem key0 : checkedKey 0 = true := by decide +kernel
private theorem key1 : checkedKey 1 = true := by decide +kernel
private theorem key2 : checkedKey 2 = true := by decide +kernel
private theorem key3 : checkedKey 3 = true := by decide +kernel
private theorem key4 : checkedKey 4 = true := by decide +kernel
private theorem key5 : checkedKey 5 = true := by decide +kernel
private theorem key6 : checkedKey 6 = true := by decide +kernel
private theorem key7 : checkedKey 7 = true := by decide +kernel
private theorem key8 : checkedKey 8 = true := by decide +kernel
private theorem key9 : checkedKey 9 = true := by decide +kernel
private theorem key10 : checkedKey 10 = true := by decide +kernel
private theorem key11 : checkedKey 11 = true := by decide +kernel
private theorem key12 : checkedKey 12 = true := by decide +kernel
private theorem key13 : checkedKey 13 = true := by decide +kernel
private theorem key14 : checkedKey 14 = true := by decide +kernel
private theorem key15 : checkedKey 15 = true := by decide +kernel
private theorem key16 : checkedKey 16 = true := by decide +kernel
private theorem key17 : checkedKey 17 = true := by decide +kernel
private theorem key18 : checkedKey 18 = true := by decide +kernel
private theorem key19 : checkedKey 19 = true := by decide +kernel
private theorem key20 : checkedKey 20 = true := by decide +kernel
private theorem key21 : checkedKey 21 = true := by decide +kernel
private theorem key22 : checkedKey 22 = true := by decide +kernel
private theorem key23 : checkedKey 23 = true := by decide +kernel
private theorem key24 : checkedKey 24 = true := by decide +kernel
private theorem key25 : checkedKey 25 = true := by decide +kernel
private theorem key26 : checkedKey 26 = true := by decide +kernel
private theorem key27 : checkedKey 27 = true := by decide +kernel
private theorem key28 : checkedKey 28 = true := by decide +kernel
private theorem key29 : checkedKey 29 = true := by decide +kernel
private theorem key30 : checkedKey 30 = true := by decide +kernel
private theorem key31 : checkedKey 31 = true := by decide +kernel

theorem block0 : table 0 16 = true := by
  have h0 : table 0 0 = true := rfl
  have h1 := step h0 key0
  have h2 := step h1 key1
  have h3 := step h2 key2
  have h4 := step h3 key3
  have h5 := step h4 key4
  have h6 := step h5 key5
  have h7 := step h6 key6
  have h8 := step h7 key7
  have h9 := step h8 key8
  have h10 := step h9 key9
  have h11 := step h10 key10
  have h12 := step h11 key11
  have h13 := step h12 key12
  have h14 := step h13 key13
  have h15 := step h14 key14
  exact step h15 key15

theorem block1 : table 16 16 = true := by
  have h0 : table 16 0 = true := rfl
  have h1 := step h0 key16
  have h2 := step h1 key17
  have h3 := step h2 key18
  have h4 := step h3 key19
  have h5 := step h4 key20
  have h6 := step h5 key21
  have h7 := step h6 key22
  have h8 := step h7 key23
  have h9 := step h8 key24
  have h10 := step h9 key25
  have h11 := step h10 key26
  have h12 := step h11 key27
  have h13 := step h12 key28
  have h14 := step h13 key29
  have h15 := step h14 key30
  exact step h15 key31

end JsProof.Test262.TypedIndices.Scalar
