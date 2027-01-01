import FlowLinear

/-! Plans without requests can be composed with any request protocol.
    The translation preserves each primitive read and write. Both
    machines receive the very same start world and return the same
    answer and world, even with different policies. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.RequestFree

variable {W A R Q' R' : Type}

def embed : Plan W Empty R A → Plan W Q' R' A
  | .done a => .done a
  | .blocked reason => .blocked reason
  | .read f => .read fun s => embed (f s)
  | .write w x => .write w (embed x)
  | .request q _ => nomatch q

variable {src : System W Empty R} {dst : System W Q' R'}
  {x : Plan W Empty R A} {s t : W} {a : A}

theorem runs_iff : Runs dst (embed x) s a t ↔ Runs src x s a t := by
  induction x generalizing s with
  | done => exact Runs.done_iff.trans Runs.done_iff.symm
  | blocked => rw [embed]; constructor <;> intro h <;> cases h
  | read f ih => exact Runs.read_iff.trans ((ih s).trans Runs.read_iff.symm)
  | write w x ih => exact Runs.write_iff.trans (ih.trans Runs.write_iff.symm)
  | request q => exact nomatch q

theorem trace_iff {e : Expansion W Empty R} {d : Expansion W Q' R'} :
    VM.Trace d (VM.start (embed x) s) (VM.start (.done a) t) ↔
      VM.Trace e (VM.start x s) (VM.start (.done a) t) :=
  VM.execution_iff.trans (runs_iff.trans VM.execution_iff.symm)

theorem effect_iff :
    Linear.effect (embed x) s = some (a,t) ↔ Runs src x s a t :=
  Linear.runs_iff.symm.trans runs_iff

end JsProof.Flow.RequestFree
