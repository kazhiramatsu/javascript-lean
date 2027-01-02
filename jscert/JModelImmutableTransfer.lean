import JModelImmutableMachine
import ObjectBufferLockConversion

/-!
Expose the shared-buffer gate, caller-defined length conversion and
commit against the post-conversion buffer. The source slot may change
during conversion and a throw short-circuits the commit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableTransfer
open Objects.Buffers Objects.Buffers.Lock
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S : Type} {s u : S} {policy : Policy} {b : Buffer} {k : Convert S} {a : Answer}

def run (policy : Policy) (b : Buffer) (k : Convert S) : Code S Answer :=
  .read fun s =>
    if b.slots.isShared then .done ⟨b,.error .shared⟩
    else Flow.Linear.fetch (k b s) fun (v,t,u) =>
      .write u <| match v with
        | .error e => .done ⟨t,.error e⟩
        | .ok n => Flow.Linear.fetch (commit policy t n) .done

theorem effect_eq :
    effect (run policy b k) s = transfer policy b k s := by
  rw [run,effect,transfer]
  cases b.slots.isShared with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide),Flow.Linear.lookup]
    cases k b s with
    | none => rfl
    | some converted =>
      obtain ⟨v,t,w⟩ := converted
      cases v with
      | error => rfl
      | ok n =>
        change effect (Flow.Linear.fetch (commit policy t n) .done) w = _
        rw [Flow.Linear.lookup]
        rfl

theorem exact_iff : Ends (run policy b k) s a u ↔ transfer policy b k s = some (a,u) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq]

theorem transition : Ends (run policy b k) s a u ↔ Transferred policy b k s (a,u) :=
  exact_iff.trans transfer_iff

theorem frozen {source dest : Buffer}
    (h : Ends (run .immutable b k) s ⟨source,.ok dest⟩ u) :
    ∃ n after, b.slots.isShared = false ∧ k b s = some (.ok n,after,u) ∧
      detach after = some source ∧ dest = ⟨.array n none,true⟩ ∧ dest.valid := by
  cases transition.mp h with
  | normal entered step commit =>
    exact ⟨_,_,start_iff.mp entered,step,commit.frozen⟩

theorem detached {n cap flag} (ok : b.slots.isShared = false)
    (step : k b s = some (.ok n,⟨.detached cap,flag⟩,u)) :
    Ends (run policy b k) s ⟨⟨.detached cap,flag⟩,.error .detached⟩ u :=
  transition.mpr (.normal (start_iff.mpr ok) step .detached)

end JsProof.JSCert.Registered.ImmutableTransfer
