import JModelImmutableTransfer
import Test262BufferProtect

/-!
The resize path checks the availability of a maximum byte length
before requesting a numeric conversion. Transfer and transferToFixedLength
use the same VM and carry forward its resulting log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableProtectStep
open Test262 Test262.BufferProtect Objects.Buffers Objects.Buffers.Lock
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableMachine (ask query put update)

variable {a : BufferProtect.Action} {n k : Nat} {b : Buffer} {f : Convert Log}
  {s t : Log} {r : Answer}

def request (a : BufferProtect.Action) (b : Buffer) (f : Convert Log) : Code Log Answer :=
  match a with
  | .resize =>
    if b.slots.limit.isNone then .done ⟨b,.error .slot⟩ else .blocked "resizable input"
  | .preserve => ImmutableTransfer.run .preserve b f
  | .fixed => ImmutableTransfer.run .fixed b f

theorem request_iff :
    Ends (request a b f) s r t ↔ command a b f s = some (r,t) := by
  cases a with
  | resize =>
    rw [request,command,AsyncMachine.relation,Flow.Linear.runs_iff]
    cases b.slots.limit <;> rfl
  | preserve | fixed => exact ImmutableTransfer.exact_iff

theorem skips (k : Convert Log) (s : Log) (n : Nat) :
    Ends (request .resize (held n) k) s ⟨held n,.error .slot⟩ s :=
  AsyncMachine.relation.mpr .done

theorem rejects (size : k ≤ 65536) :
    Ends (request a (held n) (first a)) [] ⟨held n,.error (reason a)⟩ [] ∧
    Ends (request a (held n) (hook k false)) [] ⟨held n,.error (reason a)⟩ (expected a) :=
  ⟨request_iff.mpr (initial_rejection a n),request_iff.mpr (second_rejection a n size)⟩

theorem reenter (n : Nat) (size : k ≤ 65536) :
    Ends (ImmutableTransfer.run .immutable empty (hook k false))
        [] ⟨empty,.error .detached⟩ [.valueOf] ∧
    Ends (ImmutableTransfer.run .immutable (held n) (hook k false))
        [] ⟨held n,.error .immutable⟩ [.valueOf] ∧
    Ends (ImmutableTransfer.run .immutable (raw n) (hook k true))
        [] ⟨empty,.error .detached⟩ [.valueOf,.detach] := by
  obtain ⟨gone,locked,again⟩ := rejects_after_value n size
  exact ⟨ImmutableTransfer.exact_iff.mpr gone,ImmutableTransfer.exact_iff.mpr locked,
    ImmutableTransfer.exact_iff.mpr again⟩

theorem built (size : n ≤ 65536) :
    Ends (ask fun n => Slots.create false n none) n (.array n none) n ∧
    Ends (ImmutableTransfer.run .immutable (raw n) sameLength) ([] : Log) ⟨empty,.ok (held n)⟩ [] := by
  refine ⟨query.mpr ⟨?_,rfl⟩,ImmutableTransfer.exact_iff.mpr (first_locked size)⟩
  have lt : n < 2^53 := Nat.lt_of_le_of_lt size (by decide)
  rw [Slots.create,Option.getD_none,ite_eq_left ⟨Nat.le_refl _,lt⟩]
  rfl

end JsProof.JSCert.Registered.ImmutableProtectStep
