import ObjectBufferLockTransfer

/-!
Dispatch and revalidate after an arbitrary length conversion.
The state returned by the conversion survives even if detachment or an exception intervenes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock
open JsProof.Values

abbrev Convert (S : Type) := Buffer → S → Option (Except Fault Nat × Buffer × S)

def transfer (mode : Policy) (b : Buffer) (k : Convert S) (s : S) : Option (Answer × S) :=
  if b.slots.isShared then some (⟨b,.error .shared⟩,s)
  else do
    let (v,t,u) ← k b s
    match v with
    | .error e => return (⟨t,.error e⟩,u)
    | .ok n => return (← commit mode t n,u)

inductive Transferred (mode : Policy) (b : Buffer) (k : Convert S) (s : S) : Answer × S → Prop where
  | shared : b.slots.isShared = true → Transferred mode b k s (⟨b,.error .shared⟩,s)
  | abrupt : Entered .transfer (some b) (.length b) →
      k b s = some (.error e,t,u) → Transferred mode b k s (⟨t,.error e⟩,u)
  | normal : Entered .transfer (some b) (.length b) →
      k b s = some (.ok n,t,u) → Committed mode n t answer →
      Transferred mode b k s (answer,u)

theorem start_iff : Entered .transfer (some b) (.length b) ↔ b.slots.isShared = false := by
  constructor
  · intro yes
    cases yes with | length _ notShared => exact notShared
  · exact fun ok => .length rfl ok

theorem transfer_iff : transfer mode b k s = some out ↔ Transferred mode b k s out := by
  constructor
  · intro ok
    rw [transfer] at ok
    cases shared : b.slots.isShared with
    | true => rw [shared] at ok; cases ok; exact .shared shared
    | false =>
      have entered := start_iff.mpr shared
      rw [shared,ite_eq_right (by decide)] at ok
      cases done : k b s with
      | none => rw [done] at ok; cases ok
      | some x =>
        obtain ⟨r,t,u⟩ := x
        rw [done] at ok
        cases r with
        | error => cases ok; exact .abrupt entered done
        | ok n =>
          change (commit mode t n >>= fun a => some (a,u)) = _ at ok
          cases next : commit mode t n with
          | none => rw [next] at ok; cases ok
          | some a =>
            rw [next] at ok
            cases ok
            exact .normal entered done (commit_iff.mp next)
  · intro ok
    cases ok with
    | shared yes => rw [transfer,yes]; rfl
    | abrupt guard effect => rw [transfer,start_iff.mp guard,effect]; rfl
    | normal guard effect done =>
      rw [transfer,start_iff.mp guard,effect]
      change (commit _ _ _ >>= fun a => some (a,_)) = _
      rw [commit_iff.mpr done]
      rfl

theorem detached_after_conversion (mode : Policy) (b : Buffer) (k : Convert S) (s : S)
    (ok : b.slots.isShared = false)
    (step : k b s = some (.ok n,⟨.detached cap,flag⟩,u)) :
    transfer mode b k s = some (⟨⟨.detached cap,flag⟩,.error .detached⟩,u) :=
  transfer_iff.mpr (.normal (start_iff.mpr ok) step .detached)

theorem locked_after_conversion (mode : Policy) (b : Buffer) (k : Convert S) (s : S)
    (ok : b.slots.isShared = false)
    (step : k b s = some (.ok n,⟨.array size cap,true⟩,u)) :
    transfer mode b k s = some (⟨⟨.array size cap,true⟩,.error .immutable⟩,u) :=
  transfer_iff.mpr (.normal (start_iff.mpr ok) step .immutable)

theorem abrupt_first (mode : Policy) (b : Buffer) (k : Convert S) (s : S)
    (ok : b.slots.isShared = false) (step : k b s = some (.error err,t,u)) :
    transfer mode b k s = some (⟨t,.error err⟩,u) :=
  transfer_iff.mpr (.abrupt (start_iff.mpr ok) step)

def sameLength : Convert S := fun b s => some (.ok b.slots.size,b,s)

theorem first_freeze (old : Nat) (cap : Option Nat) (s : S) (small : old < 2^53) :
    transfer .immutable ⟨.array old cap,false⟩ sameLength s =
      some (⟨⟨.detached cap,false⟩,.ok ⟨.array old none,true⟩⟩,s) := by
  have made : Slots.create false old none = some (.array old none) := by
    rw [Slots.create,Option.getD_none,ite_eq_left (show old ≤ old ∧ old < 2^53 from ⟨Nat.le_refl _,small⟩)]
    rfl
  have moved : Move.Performed .fixed (some old) (.array old cap)
      ⟨.detached cap,.array old none⟩ := .copy made
  have commit : Committed .immutable old ⟨.array old cap,false⟩
      ⟨⟨.detached cap,false⟩,.ok ⟨.array old none,true⟩⟩ :=
    Committed.moved (policy := .immutable) (n := old) moved
  exact transfer_iff.mpr (.normal (.length rfl rfl) rfl commit)

theorem locked_legacy (b : ImmutableBuffer.Block) (locked : b.immutable = true) (s : S) :
    transfer .preserve (ofBlock b) sameLength s =
      some (⟨ofBlock b,.error .immutable⟩,s) ∧
    ImmutableBuffer.Effect b .transfer (.typeError b) := by
  obtain ⟨bytes,f⟩ := b
  change f = true at locked
  subst f
  exact ⟨rfl,.protectedData rfl⟩

end JsProof.Objects.Buffers.Lock
