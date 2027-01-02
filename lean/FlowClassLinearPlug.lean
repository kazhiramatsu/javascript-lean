import FlowClassLinearScope
import FlowLinearPort

/-! Inline a closed implementation of a family of requests, without
    evaluating the program or guessing a step budget. Each response
    continues in exactly the heap returned by the inlined handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Linear.Plug
variable {W S Q R A : Type} {w t : W} {a : A} {p : Plan W Q R A}

def plug (f : Q → Code W R) : Plan W Q R A → Code W A
  | .done x => .done x
  | .blocked reason => .blocked reason
  | .read k => .read fun u => plug f (k u)
  | .write u x => .write u (plug f x)
  | .request q k => (f q).bind fun r => plug f (k r)

theorem runs {m : System W Q R} {f : Q → Code W R}
    (ok : ∀ q {s r u}, Runs machine (f q) s r u ↔ Runs m (.send q) s r u) :
    Runs machine (plug f p) w a t ↔ Runs m p w a t := by
  induction p generalizing w with
  | done x => rw [plug,Runs.done_iff,Runs.done_iff]
  | blocked => constructor <;> intro no <;> cases no
  | read k ih => rw [plug,Runs.read_iff,Runs.read_iff,ih]
  | write u x ih => rw [plug,Runs.write_iff,Runs.write_iff,ih]
  | request q k ih =>
    rw [plug,Runs.bind_iff,Runs.request_iff]
    constructor
    · rintro ⟨r,u,call,tail⟩
      obtain ⟨permit,enter⟩ := Runs.send_iff.mp ((ok q).mp call)
      exact ⟨permit,r,u,enter,(ih r).mp tail⟩
    rintro ⟨permit,r,u,enter,tail⟩
    exact ⟨r,u,(ok q).mpr (Runs.send_iff.mpr ⟨permit,enter⟩),(ih r).mpr tail⟩

def close (l : Projection S W) (f : Q → Code S R) (p : Plan W Q R A) :=
  plug (fun q => l.lift id (f q)) p

theorem closed (l : Projection S W) (f : Q → Code S R) :
    Runs machine (close l f p) w a t ↔ Runs (plain (Port.expand l f)) p w a t := by
  apply runs
  intro q s r u
  rw [lift_iff,Port.send]
  constructor
  · exact fun ⟨ran,eq⟩ => ⟨_,runs_iff.mp ran,eq.symm⟩
  rintro ⟨x,ran,rfl⟩
  rw [l.read_put]
  exact ⟨runs_iff.mpr ran,rfl⟩

theorem trace (l : Projection S W) (f : Q → Code S R) :
    VM.Trace expansion (VM.start (close l f p) w) (VM.start (.done a) t) ↔
    VM.Trace (Port.expand l f) (VM.start p w) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff,closed]

end JsProof.Flow.Linear.Plug
