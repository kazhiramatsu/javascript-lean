import JModelAsyncWaitPending

/-!
Allocate each waiter capability and its ignored reaction result as
a pair. Subscribe before resolving any promise, preserving array order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitEnroll
open Test262 Test262.AsyncAtomicNotify
open AsyncAtomicImmediate (Ledger reserved)
open Flow.Linear (Code machine)
open SourceQueue (advance update update_iff)
open Objects.Assign (bind_some_iff)
variable {s t : Ledger} {n j i : Nat}

theorem step_iff {W A : Type} {p : Code W Unit} {q : Code W A} {w z : W} {v : A} :
    Flow.Runs machine (p.bind fun _ => q) w v z ↔
      ∃ u, Flow.Runs machine p w () u ∧ Flow.Runs machine q u v z := by
  rw [Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,u,one,two⟩ => ⟨u,one,two⟩,fun ⟨u,one,two⟩ => ⟨(),u,one,two⟩⟩

def pair : Code Ledger Unit := .read fun s => .write s.alloc (.read fun u => .write u.alloc (.done ()))

theorem created : Flow.Runs machine (advance pair n) s () t ↔ create s n = t := by
  induction n generalizing s with
  | zero => exact SourceQueue.advance_zero
  | succ n ih =>
    rw [SourceQueue.advance_step,create]
    constructor
    · rintro ⟨u,done,more⟩
      have same : s.alloc.alloc = u := Option.some.inj (Flow.Linear.store_iff.mp done)
      subst u
      exact ih.mp more
    · intro eq
      exact ⟨_,.read (.write (.read (.write .done))),ih.mpr eq⟩

def listenAt (j i : Nat) : Nat → Code Ledger Unit
  | 0 => .done ()
  | n+1 => (update fun s => s.subscribe j (.slot i (j+1))).bind fun _ =>
    listenAt (j+2) (i+1) n

theorem listen_iff :
    Flow.Runs machine (listenAt j i n) s () t ↔ subscribe s j i n = some t := by
  induction n generalizing s j i with
  | zero => rw [listenAt,Flow.Runs.done_iff,subscribe,Option.some.injEq,and_iff_right rfl]
  | succ n ih =>
    rw [listenAt,step_iff,subscribe]
    constructor
    · rintro ⟨u,start,more⟩
      exact bind_some_iff.mpr ⟨u,update_iff.mp start,ih.mp more⟩
    · intro h
      obtain ⟨u,start,more⟩ := bind_some_iff.mp h
      exact ⟨u,update_iff.mpr start,ih.mpr more⟩

def all (n : Nat) : Code Ledger Unit :=
  (advance pair n).bind fun _ =>
    (listenAt 3 0 n).bind fun _ => AsyncWaitFeed.listeners

theorem all_iff : Flow.Runs machine (all n) reserved () t ↔ attach n = some t := by
  rw [all,step_iff,attach]
  constructor
  · rintro ⟨_,first,last⟩
    cases created.mp first
    obtain ⟨u,sub,listen⟩ := step_iff.mp last
    exact bind_some_iff.mpr ⟨u,listen_iff.mp sub,AsyncWaitFeed.listeners_iff.mp listen⟩
  · intro h
    obtain ⟨u,sub,listen⟩ := bind_some_iff.mp h
    exact ⟨_,created.mpr rfl,step_iff.mpr ⟨u,listen_iff.mpr sub,AsyncWaitFeed.listeners_iff.mpr listen⟩⟩

theorem armed_state (ran : Flow.Runs machine (all n) reserved () t) : Armed t n := by
  obtain ⟨_,same,good⟩ := armed n
  cases Option.some.inj (same.symm.trans (all_iff.mp ran))
  exact good

end JsProof.JSCert.Registered.AsyncWaitEnroll
