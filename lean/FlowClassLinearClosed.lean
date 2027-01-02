import FlowLinearIsolate

/-! An empty request type leaves no transition that can depend on the
    answer type. Retain the reads, writes and blocked exits exactly. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear
variable {W A R : Type}

def closed : Plan W Empty R A → Code W A
  | .done a => .done a
  | .blocked reason => .blocked reason
  | .read f => .read fun h => closed (f h)
  | .write t rest => .write t (closed rest)
  | .request q _ => nomatch q

theorem closed_iff {sys : System W Empty R} {p : Plan W Empty R A} {s a t} :
    Runs machine (closed p) s a t ↔ Runs sys p s a t := by
  induction p generalizing s with
  | done => rw [closed,Runs.done_iff,Runs.done_iff]
  | blocked => constructor <;> intro h <;> cases h
  | read f ih => rw [closed,Runs.read_iff,Runs.read_iff]; exact ih ..
  | write t rest ih => rw [closed,Runs.write_iff,Runs.write_iff]; exact ih (s := t)
  | request q => exact nomatch q

theorem closed_trace {e : Expansion W Empty R} {p : Plan W Empty R A} {s a t} :
    VM.Trace expansion (VM.start (closed p) s) (VM.start (.done a) t) ↔
      VM.Trace e (VM.start p s) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff,closed_iff]

end JsProof.Flow.Linear
