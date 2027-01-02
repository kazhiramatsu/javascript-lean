import JSourceForInputLaunch

/-! Exact call outcomes and machine divergence for every list of JavaScript arguments. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {jump : Bool} {args : List Val}

theorem GuardInput.returned (off : Flow.truth (GuardInput.actual args) = false) (jump : Bool) :
    let m := GuardInput.program jump
    Runs (system m) (call m "spin" args) (Flow.Module.initial m)
      (.ok .undef) (Flow.Module.initial m) := by
  intro m
  obtain ⟨stack,entry,exit⟩ := GuardInput.reaches jump args
  have step := GuardInput.test_step jump args stack
  rw [off] at step
  exact VM.execution_iff.mp (entry.trans (.next step exit))

theorem GuardInput.spinning (on : Flow.truth (GuardInput.actual args) = true) (jump : Bool) :
    VM.Spins (expand (GuardInput.program jump)) (GuardInput.launch jump args) := by
  obtain ⟨stack,entry,_⟩ := GuardInput.reaches jump args
  refine VM.Spins.before ?_ entry
  apply VM.recurring (fun point => ∃ k : GuardInput.Stack Reply,
    point = GuardInput.testing jump args k) ⟨stack,rfl⟩
  rintro _ ⟨k,rfl⟩
  have step := GuardInput.test_step jump args k
  rw [on] at step
  exact ⟨_,_,step,GuardInput.back jump args k,_,rfl⟩

theorem GuardInput.runs_iff (jump : Bool) (args : List Val) (out : Reply) (t : Flow.World) :
    let m := GuardInput.program jump
    Runs (system m) (call m "spin" args) (Flow.Module.initial m) out t ↔
      Flow.truth (GuardInput.actual args) = false ∧ out = .ok .undef ∧ t = Flow.Module.initial m := by
  intro m
  cases bit : Flow.truth (GuardInput.actual args) with
  | false =>
    have actual := GuardInput.returned bit jump
    exact ⟨fun ran => ⟨rfl,ran.deterministic actual⟩,fun h => by rw [h.2.1, h.2.2]; exact actual⟩
  | true =>
    exact iff_of_false (fun ran => (GuardInput.spinning bit jump).no_result ran)
      (fun h => by cases h.1)

theorem GuardInput.spins_iff (jump : Bool) (args : List Val) :
    VM.Spins (expand (GuardInput.program jump)) (GuardInput.launch jump args) ↔
      Flow.truth (GuardInput.actual args) = true := by
  refine ⟨?_,fun on => GuardInput.spinning on jump⟩
  intro infinite
  cases bit : Flow.truth (GuardInput.actual args) with
  | true => rfl
  | false => exact False.elim (infinite.no_result (GuardInput.returned bit jump))

theorem GuardInput.evaluate (jump : Bool) (args : List Val) (budget : Nat) :
    let m := GuardInput.program jump
    Flow.execute m budget "spin" args =
      if Flow.truth (GuardInput.actual args) || budget < 7 then .exhausted
      else .done (.ok .undef) (Flow.Module.initial m) := by
  intro m
  cases bit : Flow.truth (GuardInput.actual args) with
  | true => exact (GuardInput.spinning bit jump).exhausted budget
  | false =>
    rcases budget with _|_|_|_|_|_|k
    all_goals try rfl
    have turn : Flow.run (expand m) (k+2) (expand m (GuardInput.request jump)) (GuardInput.realm m args) =
        .done (.ok .undef) (GuardInput.realm m args) := by
      have h : Flow.run (expand m) (k+2) (expand m (GuardInput.request jump)) (GuardInput.realm m args) =
          Flow.run (expand m) (k+1) (GuardInput.afterTest m jump (Flow.truth (GuardInput.actual args)))
            (GuardInput.realm m args) := by cases args <;> rfl
      rw [h,bit]
      rfl
    change Flow.run (expand m) (k+6) (.request _ _) _ = _
    rw [Flow.run]
    conv in Flow.run (expand m) (k+5) _ _ =>
      change Flow.run (expand m) (k+5) (.read _) _
      rw [Flow.run]
      change Flow.run (expand m) (k+4) (.write _ _) _
      rw [Flow.run]
      change Flow.run (expand m) (k+3) (.request (GuardInput.request jump) _) (GuardInput.realm m args)
      rw [Flow.run,turn]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Bool.false_or,decide_eq_true_eq,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_left 7 k))]
      rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.returned
#print axioms JsProof.JSCert.Source.GuardInput.spinning
#print axioms JsProof.JSCert.Source.GuardInput.runs_iff
#print axioms JsProof.JSCert.Source.GuardInput.spins_iff
#print axioms JsProof.JSCert.Source.GuardInput.evaluate
