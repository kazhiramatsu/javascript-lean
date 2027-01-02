import FlowClassLinearClosed
import FlowComponent

/-! A closed sequence can precede a request-using helper in the same
    state. No assumptions on helper expansion or permission are needed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear
variable {W A Q R : Type}

def adapter : Component W Empty Empty W Q R where
  view := id
  put := fun _ t => t
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip x := nomatch x

theorem adapter_fits (sys : System W Q R) : adapter.Fits machine sys :=
  ⟨(fun q => nomatch q),fun q => nomatch q⟩

def inject (p : Code W A) : Plan W Q R A := adapter.lift id p

theorem inject_iff {sys : System W Q R} {p : Code W A} {s a t} :
    Runs sys (inject p) s a t ↔ Runs machine p s a t := by
  rw [inject,(adapter_fits sys).runs_iff]
  exact ⟨And.left,fun hit => ⟨hit,rfl⟩⟩

theorem inject_trace {exp : Expansion W Q R} {p : Code W A} {s a t} :
    VM.Trace exp (VM.start (inject p) s) (VM.start (.done a) t) ↔
      VM.Trace expansion (VM.start p s) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff,inject_iff]

end JsProof.Flow.Linear
