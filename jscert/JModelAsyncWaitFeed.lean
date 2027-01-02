import JModelAsyncWaitElements
import JModelModuleSourceQueue

/-!
For each immediate element, settle its own promise then allocate and
register the ignored reaction result. The two outer listeners attach
after the inputs, including the nonempty precondition of this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitFeed
open Test262 Test262.AsyncAtomicImmediate
open Values (Datum)
open SourceQueue (update update_iff)
open Flow.Linear (Code machine)
open Flow (Runs)
open Objects.Assign (bind_some_iff)
variable {s t : Ledger} {i : Nat} {x : Datum} {xs : List Datum}

def enqueue (i : Nat) (x : Datum) : Code Ledger Unit :=
  .read fun s =>
    (update fun u => u.alloc.settle s.fresh (.fulfilled (.scalar x))).bind fun _ =>
      update fun u => u.alloc.subscribe s.fresh (.slot i u.fresh)

theorem enqueue_iff : Flow.Runs machine (enqueue i x) s () t ↔ push s i x = some t := by
  rw [enqueue,Flow.Runs.read_iff,Flow.Runs.bind_iff,push]
  constructor
  · rintro ⟨_,u,one,two⟩
    have settled := update_iff.mp one
    have subscribed := update_iff.mp two
    exact bind_some_iff.mpr ⟨u,settled,subscribed⟩
  · intro h
    obtain ⟨u,one,two⟩ := bind_some_iff.mp h
    exact ⟨(),u,update_iff.mpr one,update_iff.mpr two⟩

theorem preserves (h : Flow.Runs machine (enqueue i x) s () t) {k : Nat} (live : k < s.fresh) :
    t.lookup k = s.lookup k ∧ t.queue = s.queue ++ [entry i (s.fresh+1) x] := by
  have same := Option.some.inj ((enqueue_iff.mp h).symm.trans (push_eq s i x))
  rw [same]
  exact ⟨pushed_keeps s i x live,rfl⟩

def feed (i : Nat) : List Datum → Code Ledger Unit
  | [] => .done ()
  | x :: xs => (enqueue i x).bind fun _ => feed (i+1) xs

theorem feed_iff : Flow.Runs machine (feed i xs) s () t ↔ distribute s i xs = some t := by
  induction xs generalizing s i with
  | nil =>
    rw [feed,Flow.Runs.done_iff,distribute,Option.some.injEq,and_iff_right rfl]
  | cons x xs ih =>
    rw [feed,Flow.Runs.bind_iff,distribute]
    constructor
    · rintro ⟨_,u,one,more⟩; exact bind_some_iff.mpr ⟨u,enqueue_iff.mp one,ih.mp more⟩
    · intro h
      obtain ⟨u,one,more⟩ := bind_some_iff.mp h
      exact ⟨(),u,enqueue_iff.mpr one,ih.mpr more⟩

def listeners : Code Ledger Unit :=
  (update fun s => s.subscribe 0 .examine).bind fun _ => update fun s => s.subscribe 1 .signal

theorem listeners_iff : Flow.Runs machine listeners s () t ↔ listen s = some t := by
  rw [listeners,Flow.Runs.bind_iff,listen]
  constructor
  · rintro ⟨_,u,one,two⟩
    have a := update_iff.mp one
    have b := update_iff.mp two
    exact bind_some_iff.mpr ⟨u,a,b⟩
  · intro h
    obtain ⟨u,one,two⟩ := bind_some_iff.mp h
    exact ⟨(),u,update_iff.mpr one,update_iff.mpr two⟩

def opening (xs : List Datum) : Code Ledger Unit :=
  Flow.Linear.insist (!xs.isEmpty) ((feed 0 xs).bind fun _ => listeners)

theorem opening_iff : Flow.Runs machine (opening xs) reserved () t ↔ launch xs = some t := by
  rw [opening,AsyncWaitInput.guard_iff,Flow.Runs.bind_iff,launch]
  constructor
  · rintro ⟨valid,_,u,queued,attached⟩
    refine bind_some_iff.mpr ⟨(),by rw [valid];rfl,?_⟩
    exact bind_some_iff.mpr ⟨u,feed_iff.mp queued,listeners_iff.mp attached⟩
  · intro h
    obtain ⟨_,ok,h⟩ := bind_some_iff.mp h
    obtain ⟨u,queued,attached⟩ := bind_some_iff.mp h
    exact ⟨GeneratorMeta.guarded ok,(),u,feed_iff.mpr queued,listeners_iff.mpr attached⟩

end JsProof.JSCert.Registered.AsyncWaitFeed
