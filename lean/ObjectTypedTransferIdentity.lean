import ObjectTypedTransferClone

/-!
ECMA-262 (2025) §23.2.3.26.1. The CloneArrayBuffer path can be
observable even when source and destination physical ranges coincide.
After a successful copy back to the same position, no byte in the
data store has changed. This includes arbitrary NaN payloads, byte
orders, and positions outside the requested transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Transfer

open DataViews (Bytes)

theorem Moved.identity {atByte : Octets} {h k : Bytes} {n : Nat}
    (steps : Moved atByte atByte h n k) (b p : Nat) : k b p = h b p := by
  induction steps with
  | done => rfl
  | @next i data value previous source ih =>
    rw [Octets.store]
    by_cases hit : b = atByte.block ∧ p = atByte.start+i
    · rw [ite_eq_left hit,← source,previous.next_read,hit.1,hit.2];rfl
    · rw [ite_eq_right hit]
      exact ih

theorem Copied.identity {a b : Witness} {start n m : Nat} {h k : Bytes}
    (done : Copied a b start n m h k) (atSource : position b.view start = origin a.view)
    (block byte : Nat) : k block byte = h block byte := by
  have move := done.transfer
  rw [atSource] at move
  exact move.identity block byte

end JsProof.Objects.TypedArrays.Transfer
