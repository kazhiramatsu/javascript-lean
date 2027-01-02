import JModelAtomicPermitRoute
import JModelPipeline

/-!
An actual synchronous wait reaches the host permission gate after
index, value and timeout conversion. Those exact effects are retained
even when CanBlock is false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicPermitFile
open Test262 Test262.AtomicPermit
open AsyncMachine (Ends)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicPermit.Program} {n : Nat}

def Evidence (p : AtomicPermit.Program) (n : Nat) :=
  p.test.valid ⟨false,layout p.big,.none⟩ = true ∧
  (call p.big).route (layout p.big) .none = ⟨.pending (pending p.big),history p.big⟩ ∧
  AtomicPermitRoute.Stops false (layout p.big) .none (call p.big) p.test.expected
    (history p.big) ∧ n = 1

theorem evidence_iff : Evidence p n ↔ AtomicPermit.Runs strict p n :=
  ⟨fun ⟨valid,reached,caught,count⟩ =>
    ⟨valid,reached,AtomicPermitRoute.stopped.mp caught,count⟩,
    fun h => ⟨h.valid,h.entry,AtomicPermitRoute.stopped.mpr h.caught,h.count⟩⟩

theorem denied (ok : Evidence p n) (prior : List AtomicWaitGate.Event)
    (k : WaitEvents.ResumePlan (List AtomicWaitGate.Event)) :
    p.expected = .typeError ∧
    Ends (AtomicPermitRoute.route false (layout p.big) .none (call p.big)
      AtomicWaitGate.remember k) prior (.error .typeError)
        (prior ++ [.convert .index,.convert (layout p.big).valueSlot,.convert .timeout]) := by
  have stops := (AtomicPermitRoute.disabled p.big false).mpr rfl
  have seen := stops _ AtomicWaitGate.remember k prior
  rw [AtomicWaitGate.remembered] at seen
  exact ⟨((evidence_iff (strict := false)).mp ok).expected,seen⟩

theorem file : AtomicPermit.Pass strict src ↔
    Accepted sys s AtomicPermit.lex AtomicPermit.parse strict src
      (fun p => ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicPermitFile
