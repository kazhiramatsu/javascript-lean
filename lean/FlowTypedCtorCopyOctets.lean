import FlowLinear
import ObjectTypedTransferClone

/-! Copy raw bytes from the immutable source snapshot when buffer
identities coincide, or from the current store when they differ.
Either case preserves every payload bit and the untouched regions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TypedTransfer
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Transfer
open Objects.DataViews (Bytes)
open Linear (Code machine expansion)
variable {src dst : Octets} {h t : Bytes} {n : Nat}

def moves (src dst : Octets) (saved : Option (Nat → UInt8)) : Nat → Code Bytes Unit
  | 0 => .done ()
  | n+1 =>
    (moves src dst saved n).bind fun _ =>
      .read fun current =>
        .write (dst.store current n (sourceByte src saved current n)) (.done ())

theorem moves_iff :
    Runs machine (moves src dst (frozen src dst h) n) h () t ↔ Moved src dst h n t := by
  induction n generalizing t with
  | zero =>
    constructor
    · rw [moves]
      intro ok; cases ok; exact .done
    · intro ok; cases ok; exact .done
  | succ n ih =>
    rw [moves,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,previous,step⟩
      rw [Runs.read_iff,Runs.write_iff] at step
      cases step
      exact .next (ih.mp previous) rfl
    · intro ok
      cases ok with
      | next previous eq =>
        cases eq
        exact ⟨(),_,ih.mpr previous,.read (.write .done)⟩

def clone (a b : Witness) (start : Nat) : Code Bytes Unit :=
  .read fun old =>
    let src := origin a.view
    let dst := position b.view start
    moves src dst (frozen src dst old) a.byteLength

theorem clone_iff {a b : Witness} {start : Nat} :
    VM.Trace expansion (VM.start (clone a b start) h) (VM.start (.done ()) t) ↔
      t = rawCopy a b start h := by
  rw [VM.execution_iff,clone,Runs.read_iff]
  dsimp only
  rw [moves_iff]
  exact ⟨Moved.exact,fun eq => eq.symm ▸ moved _ _ _ _⟩

theorem clone_agrees {s : Bytes} (same : ∀ id pos, s id pos = h id pos)
    (a b : Witness) (start : Nat) :
    ∀ id pos, rawCopy a b start s id pos = rawCopy a b start h id pos := by
  unfold rawCopy
  generalize origin a.view = src
  generalize position b.view start = dst
  generalize a.byteLength = count
  induction count with
  | zero => exact same
  | succ n ih =>
    intro id pos
    rw [octets,octets]
    dsimp only
    rw [Octets.store,Octets.store]
    by_cases here : id = dst.block ∧ pos = dst.start+n
    · rw [ite_eq_left here,ite_eq_left here,(moved _ _ s n).next_read,
        (moved _ _ h n).next_read]
      exact same _ _
    · rw [ite_eq_right here,ite_eq_right here]
      exact ih _ _

end JsProof.Flow.TypedTransfer
