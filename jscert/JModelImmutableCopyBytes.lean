import JModelImmutableCopyPaint

/-!
The VM computes a concrete copied array. Object allocation contracts
constrain the target only in its live range and preserve every other
buffer. Keep that precise boundary in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableCopyBytes
open Test262 Test262.BufferCopy Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Move Objects.DataViews
open AsyncMachine (Ends)
open Flow.Linear (Code)

variable {src dst old next : Nat} {h t : Bytes} {large : Bool}

def move (src dst old next : Nat) : Code Bytes Unit :=
  .read fun s => .write (copied src dst old next s) (.done ())

def Moved (src dst old next : Nat) (h t : Bytes) :=
  src ≠ dst ∧ ∃ out, Ends (move src dst old next) h () out ∧
    ∀ id pos, id ≠ dst ∨ pos < next → t id pos = out id pos

theorem moved_iff : Moved src dst old next h t ↔ Copy src dst old next h t := by
  have canonical : Ends (move src dst old next) h () (copied src dst old next h) := by
    rw [AsyncMachine.relation,Flow.Linear.runs_iff]
    rfl
  constructor
  · rintro ⟨fresh,out,done,same⟩
    obtain ⟨_,rfl⟩ := AsyncMachine.unique done canonical
    have exactCopy := copy_bytes fresh old next h
    exact ⟨fresh,
      fun id away i => (same id i (.inl away)).trans (exactCopy.frame id away i),
      fun i live original => (same _ i (.inr live)).trans (exactCopy.retained i live original),
      fun i live extra => (same _ i (.inr live)).trans (exactCopy.expanded i live extra)⟩
  · intro c
    exact ⟨c.fresh,_,canonical,fun _ _ => c.sameBytes (copy_bytes c.fresh old next h)⟩

def Saved (n k : Nat) (h : Bytes) (large : Bool) (t : Bytes) :=
  match large with
  | true => n < k ∧ t = h
  | false => k ≤ n ∧ Moved 0 4 n k h t ∧ (live 4 k none).length = some k

theorem saved_iff : Saved old next h large t ↔ Snapshot old next h large t := by
  constructor
  · cases large with
    | true => rintro ⟨larger,rfl⟩; exact .grow larger
    | false => rintro ⟨size,move,len⟩; exact .keep size (moved_iff.mp move) len
  · intro snap
    cases snap with
    | grow big => exact ⟨big,rfl⟩
    | keep size move len => exact ⟨size,moved_iff.mpr move,len⟩

theorem byte {i : Nat} (done : Moved src dst old next h t) (inside : i < next) :
    t dst i = if i < old then h src i else 0 :=
  (moved_iff.mp done).determined inside

end JsProof.JSCert.Registered.ImmutableCopyBytes
