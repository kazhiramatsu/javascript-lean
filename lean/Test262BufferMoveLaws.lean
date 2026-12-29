import Test262BufferMoveRun

/-!
Arbitrary source and destination lengths. Every observed byte before the old boundary
is the original byte. Every expected byte between the old and new boundary is zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMove
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Move


open DataViews

theorem encoded {v : Nat} (small : v < 256) :
    Format.uint8.encode (sizeValue v) = some (v,false) ∧
    Format.uint8.decode v = sizeValue v := by
  have exactValue : integral (.ofNat v) = Int.ofNat v :=
    integral_exact (n := .ofNat v) (Nat.le_trans (Nat.le_of_lt small) (by decide))
  have rem : (Int.ofNat v) % (Int.ofNat 256) = Int.ofNat v :=
    Int.emod_eq_of_lt (Int.natCast_nonneg v) (Int.ofNat_lt.mpr small)
  constructor
  · change some ((((integral (.ofNat v)) % (Int.ofNat 256)).toNat),false) = _
    rw [exactValue,rem]; rfl
  · change sizeValue (((Int.ofNat v) % (Int.ofNat 256)).toNat) = _
    rw [rem]; rfl

theorem Runs.retained {strict p r i v} (ok : Runs strict p r)
    (item : entry p.contents i = some v) (small : v < 256) (inside : i < p.length.getD p.size) :
    entry p.expected i = some (.number (.ofNat v)) := by
  have bound : i < p.expected.length := ok.extent.2.2.symm ▸ inside
  obtain ⟨x,setup,checked,rfl⟩ := ok
  have valid : i < x.result.dest.size := by rw [setup.sizes.2.2.2.2.1]; exact inside
  obtain ⟨raw,encode,read⟩ := setup.byte true item valid
  obtain ⟨enc,dec⟩ := encoded small
  rw [enc] at encode
  cases encode
  rw [dec] at read
  obtain ⟨_,value⟩ := entry_bound.mpr bound
  have observed := checked.seen.at_offset value true
  rw [Nat.zero_add,read] at observed
  exact value.trans
    (congrArg some (Objects.Value.primitive.inj observed.symm))

theorem Runs.zeroed {strict p r i} (ok : Runs strict p r) (grow : p.size ≤ i)
    (inside : i < p.length.getD p.size) : entry p.expected i = some (.number (.ofNat 0)) := by
  have bound : i < p.expected.length := ok.extent.2.2.symm ▸ inside
  obtain ⟨x,setup,checked,rfl⟩ := ok
  have valid : i < x.result.dest.size := by rw [setup.sizes.2.2.2.2.1]; exact inside
  obtain ⟨_,value⟩ := entry_bound.mpr bound
  have observed := checked.seen.at_offset value true
  rw [Nat.zero_add,setup.padded true grow valid] at observed
  exact value.trans
    (congrArg some (Objects.Value.primitive.inj observed.symm))

end JsProof.Test262.BufferMove
