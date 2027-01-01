import JSourceReplayKey

/-! Decide the exact conversion obligations. In the large-index
branch the arithmetic of the signed model cannot equal the requested
nonnegative index. A miss can instead agree by a spelling change. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


def StringReplay.adjusted (k : Text) : Int :=
  if k = StringReplay.unitsOf "foo" then 0
  else if k = StringReplay.unitsOf "NaN" then 0
  else if k = StringReplay.unitsOf "Infinity" then 0
  else if k = StringReplay.unitsOf "-1" then -1
  else if k = StringReplay.unitsOf "4294967295" then -1
  else StringReplay.signed k

theorem StringReplay.adjusted_eq (k : Text) :
    StringReplay.adjusted k = StringReplay.signed k := by
  unfold StringReplay.adjusted
  split
  next e => exact e.symm ▸ StringReplay.foo.symm
  split
  next e => exact e.symm ▸ StringReplay.nan.symm
  split
  next e => exact e.symm ▸ StringReplay.infinite.symm
  split
  next e => exact e.symm ▸ StringReplay.negative.symm
  split
  next e => exact e.symm ▸ StringReplay.wrapped.symm
  rfl

def StringReplay.different (k : Text) : Bool :=
  !(units k == text (numberString (.ofNat (StringReplay.adjusted k).natAbs)))

theorem StringReplay.different_iff {k : Text} {key : E .t_string} (hk : key.val = units k) :
    StringReplay.different k = true ↔ key ≠ StringReplay.round key := by
  rw [StringReplay.changes hk, StringReplay.different, StringReplay.adjusted_eq,
    Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (T.beq_iff _ _)

def StringReplay.canonical (i : Nat) : Bool :=
  if i < 10 ∨ i = 11 ∨ i = 2147483647 then true
  else if 2147483648 ≤ i then false
  else decide (StringReplay.signed (ByteIndex.digits i) = (i:Int)) &&
    (text (numberString (.ofNat i)) == units (ByteIndex.digits i))

theorem StringReplay.canonical_iff (i : Nat) :
    StringReplay.canonical i = true ↔ ByteIndex.Arithmetic i := by
  unfold StringReplay.canonical
  split
  next fast =>
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    rcases fast with small | rfl | rfl
    · exact ByteIndex.single_digit small
    · exact StringReplay.eleven
    · exact ByteIndex.last_safe
  split
  next large =>
    exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (ByteIndex.excluded large h)⟩
  rw [Bool.and_eq_true,decide_eq_true_iff,T.beq_iff]
  rfl

theorem StringReplay.too_large {i : Nat} (large : 2147483648 ≤ i) :
    StringReplay.canonical i = false :=
  Bool.eq_false_iff.mpr fun h => ByteIndex.excluded large ((StringReplay.canonical_iff i).mp h)

theorem StringReplay.key_iff {q : Subscript} {k : Text} :
    q.key = some k ↔ Resolves q k := by
  refine ⟨resolves,?_⟩
  rintro ⟨a,d,t,c,_⟩
  rw [Subscript.key,t,Option.bind_some,JsProof.Test262.StringExotic.convert]
  rw [c]
  exact ite_eq_left a

def StringReplay.valid (k : Text) : Bool := k.all (· < 65536)

theorem StringReplay.valid_iff (k : Text) :
    StringReplay.valid k = true ↔ Text.Valid k := by
  simp only [StringReplay.valid,List.all_eq_true,decide_eq_true_iff]
  rfl


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.adjusted_eq
#print axioms JsProof.JSCert.Source.StringReplay.different_iff
#print axioms JsProof.JSCert.Source.StringReplay.canonical_iff
#print axioms JsProof.JSCert.Source.StringReplay.too_large
#print axioms JsProof.JSCert.Source.StringReplay.key_iff
#print axioms JsProof.JSCert.Source.StringReplay.valid_iff
