import ObjectBufferLockConversion
import ObjectDataViewIndex

/-!
Transfer to an immutable buffer for natural lengths and the explicit undefined case.
There is no check against the old resizable bound for a fixed destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock
open JsProof.Values DataViews

def requested (len : Option Nat) : Convert Unit :=
  match len with
  | none => sameLength
  | some n => fun b s =>
      let value := match toIndex (.ofNat n) with
        | .ok k => Except.ok k
        | .error _ => .error Fault.range
      some (value,b,s)

theorem requested_ok {len : Option Nat} (old : Nat) (cap : Option Nat)
    (small : len.getD old ≤ ArraySearch.limit) :
    requested len ⟨.array old cap,false⟩ () =
      some (.ok (len.getD old),⟨.array old cap,false⟩,()) := by
  cases len with
  | none => rfl
  | some n =>
    change n ≤ _ at small
    rw [requested,index_natural small]
    rfl

def receiver (n : Nat) (cap : Option Nat) : Buffer := ⟨.array n cap,false⟩

def frozen (cap : Option Nat) (n : Nat) : Answer :=
  ⟨⟨.detached cap,false⟩,.ok ⟨.array n none,true⟩⟩

theorem freeze_commit {n : Nat} (old : Nat) (cap : Option Nat)
    (small : n ≤ ArraySearch.limit) :
    Committed .immutable n (receiver old cap) (frozen cap n) := by
  have bound : n < 2^53 := Nat.lt_of_le_of_lt small (by decide)
  have alloc : Slots.create false n none = some (.array n none) := by
    rw [Slots.create,Option.getD_none,ite_eq_left (show n ≤ n ∧ n < 2^53 from
      ⟨Nat.le_refl _,bound⟩)]
    rfl
  have oldRule : Move.Performed .fixed (some n) (.array old cap)
      ⟨.detached cap,.array n none⟩ := .copy alloc
  exact Committed.moved (policy := .immutable) (n := n) oldRule

theorem freeze_length {len : Option Nat} (old : Nat) (cap : Option Nat)
    (small : len.getD old ≤ ArraySearch.limit) :
    transfer .immutable (receiver old cap) (requested len) () =
      some (frozen cap (len.getD old),()) :=
  transfer_iff.mpr (.normal (.length rfl rfl)
    (requested_ok old cap small) (freeze_commit old cap small))

theorem freeze_observations {b old target k}
    (moved : Committed .immutable k b ⟨old,.ok target⟩) :
    inspect .detached (some old.slots) = .normal (flagValue true) ∧
    enter .getter (some target) = .observed true ∧
    inspect .resizable (some target.slots) = .normal (flagValue false) ∧
    inspect (.byteLength false) (some target.slots) = .normal (sizeValue k) ∧
    inspect (.maxByteLength false) (some target.slots) = .normal (sizeValue k) := by
  obtain ⟨d,eq,_⟩ := moved.frozen
  rw [(detach_iff.mp d).2.2,eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem freeze_at {n k src dst : Nat} (cap : Option Nat) (fresh : src ≠ dst)
    (small : k ≤ ArraySearch.limit) (h : Bytes) (le : Bool) {i : Nat} (valid : i < k) :
    Move.peek dst (Move.copied src dst n k h) le i =
      if i < n then Move.peek src h le i else sizeValue 0 := by
  have committed := freeze_commit n cap small
  have effect := committed.bytes fresh h
  exact effect.index valid le

end JsProof.Objects.Buffers.Lock
