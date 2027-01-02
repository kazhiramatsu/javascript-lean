import FlowLinearStore

/-!
Queue programs update the current journal in place. Each transition
has a single continuation. A bounded prefix exposes the exact journal
used by the suffix, even if a reaction appends new jobs during the run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceQueue
open Flow (Runs)
open Flow.Linear (Code machine store store_iff store_then)
variable {W : Type} {s t : W} {a : Code W Unit} {n : Nat}

def update (f : W → Option W) : Code W Unit :=
  .read fun state => Flow.Linear.fetch (f state) fun next => .write next (.done ())

theorem update_eq (f : W → Option W) (s : W) : store (update f) s = f s := by
  rw [update,Flow.Linear.store_read]
  cases f s <;> rfl

theorem update_iff {f : W → Option W} : Runs machine (update f) s () t ↔ f s = some t := by
  rw [store_iff,update_eq]

def advance (a : Code W Unit) : Nat → Code W Unit
  | 0 => .done ()
  | n+1 => a.bind fun _ => advance a n

theorem advance_step : Runs machine (advance a (n+1)) s () t ↔
    ∃ u, Runs machine a s () u ∧ Runs machine (advance a n) u () t := by
  rw [advance,Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,u,left,right⟩ => ⟨u,left,right⟩,fun ⟨u,left,right⟩ => ⟨(),u,left,right⟩⟩

theorem advance_zero : Runs machine (advance a 0) s () t ↔ s = t := by
  rw [advance,store_iff]
  exact ⟨fun h => Option.some.inj h,fun h => by cases h; rfl⟩

theorem cut (left right : Nat) : Runs machine (advance a (left+right)) s () t ↔
    ∃ u, Runs machine (advance a left) s () u ∧ Runs machine (advance a right) u () t := by
  induction left generalizing s with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨fun h => ⟨s,advance_zero.mpr rfl,h⟩,
      fun ⟨_,one,two⟩ => by cases advance_zero.mp one; exact two⟩
  | succ n ih =>
    rw [Nat.succ_add,advance_step]
    constructor
    · rintro ⟨u,one,tail⟩
      obtain ⟨v,rest,last⟩ := ih.mp tail
      exact ⟨v,advance_step.mpr ⟨u,one,rest⟩,last⟩
    · rintro ⟨v,first,last⟩
      obtain ⟨u,one,tail⟩ := advance_step.mp first
      exact ⟨u,one,ih.mpr ⟨v,tail,last⟩⟩

theorem unique {u : W} (h : Runs machine a s () t) (j : Runs machine a s () u) : t = u :=
  Option.some.inj ((store_iff.mp h).symm.trans (store_iff.mp j))

end JsProof.JSCert.Registered.SourceQueue
