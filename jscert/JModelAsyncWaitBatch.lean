import JModelAsyncWaitSend

/-!
Read the shared zero cell once per action. Keep the source suspended
flag alongside the result and connect the normalized timeout back to
the precise source number and conversion event history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitBatch
open Test262 Test262.AsyncAtomicFast
open AtomicAgent (View)
open AtomicImmediate (Context)
open Flow.Linear (Code machine)
variable {v : View} {ctx : Context} {qs : List Report} {rs : List Sent} {word : Nat}

def prepare (v : View) (ctx : Context) : List Report → Code Nat (List Sent)
  | [] => .done []
  | r :: more => (AsyncWaitInput.read ⟨v.layout,ctx⟩ (query v r)).bind fun reply =>
      (prepare v ctx more).bind fun tail => .done (⟨r.suspended,reply⟩ :: tail)

theorem prepare_iff :
    Flow.Runs machine (prepare v ctx qs) 0 rs word ↔ Batch v ctx qs rs ∧ 0 = word := by
  induction qs generalizing rs with
  | nil =>
    rw [prepare,Flow.Runs.done_iff]
    exact ⟨fun ⟨eq,same⟩ => by cases eq; exact ⟨.empty,same⟩,
      fun ⟨h,same⟩ => by cases h; exact ⟨rfl,same⟩⟩
  | cons q qs ih =>
    rw [prepare,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨x,u,read,more⟩
      obtain ⟨now,rfl⟩ := AsyncWaitInput.read_iff.mp read
      obtain ⟨tail,t,rec,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp last
      obtain ⟨others,same⟩ := ih.mp rec
      exact ⟨.cons now others,same⟩
    · rintro ⟨run,same⟩
      cases run with
      | cons first more =>
        exact ⟨_,_,AsyncWaitInput.read_iff.mpr ⟨first,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨more,same⟩,.done⟩⟩

theorem origin (h : Flow.Runs machine (prepare v ctx qs) 0 rs word) {r : Sent} (hit : r ∈ rs) :
    ∃ q ∈ qs, r.suspended = q.suspended ∧ r.reply.answer = .timed ∧
      ∃ n, numeric ctx q.parameter = some (r.reply.trace,n) ∧ AtomicImmediate.clamp n = .zero := by
  obtain ⟨q,inList,flag,read⟩ := (prepare_iff.mp h).1.occurrence hit
  exact ⟨q,inList,flag.symm,read.exact⟩

end JsProof.JSCert.Registered.AsyncWaitBatch
