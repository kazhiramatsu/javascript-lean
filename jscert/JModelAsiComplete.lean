import JModelAsiStatement
import FlowRun

/-!
The recursive loop contract is closed under a single expansion.
A machine trace supplies a finite budget for the executable evaluator.
More iterations cannot alter a result once the program has returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

theorem done {i : Nat} {l : Asi.Loop}
    (hit : l.turn b v s = some (.done c,t)) :
    l.spin (i+1) b v s = some (c,t) := by
  rw [Loop.spin,hit]
  rfl

theorem more {i : Nat} {l : Asi.Loop} {value : Datum}
    (hit : l.turn b v s = some (.more value,u))
    (tail : l.spin i true value u = some (c,t)) :
    l.spin (i+1) b v s = some (c,t) := by
  rw [Loop.spin,hit]
  exact tail

theorem closed (q : Head) (s : Asi.Scope) (c : Asi.Completion) (t : Asi.Scope)
    (ok : Allows (expand q) s c t) : Stable q s c t := by
  obtain ⟨step,u,body,tail⟩ := RequestLayer.bind.mp ok
  obtain ⟨n,visit⟩ := stable_turn body
  cases step with
  | done out =>
    change out = c ∧ u = t at tail
    obtain ⟨rfl,rfl⟩ := tail
    refine ⟨n+1,?_⟩
    intro fuel ge rounds gb
    cases rounds with
    | zero => cases gb
    | succ r => exact done (visit fuel (Nat.le_of_succ_le ge))
  | more value =>
    obtain ⟨m,after⟩ := requested.mp tail
    refine ⟨max n m + 1,?_⟩
    intro fuel ge rounds gb
    have high := Nat.le_of_succ_le ge
    cases rounds with
    | zero => cases gb
    | succ r =>
      have visited := visit fuel (Nat.le_trans (Nat.le_max_left n m) high)
      have rest := after fuel (Nat.le_trans (Nat.le_max_right n m) high) r
        (Nat.le_trans (Nat.le_max_right n m) (Nat.le_of_succ_le_succ gb))
      exact more visited rest

theorem stable (run : Trace (compile p) s c t) : Eventually p s c t :=
  eventually (RequestLayer.induction_rule closed (trace_iff.mp run))

theorem complete : Asi.Runs p s c t ↔ Trace (compile p) s c t := by
  constructor
  · exact fun ran => trace_iff.mpr (runs ran)
  · intro path
    obtain ⟨fuel,big⟩ := stable path
    exact Asi.sound (big fuel (Nat.le_refl _))

theorem evaluated :
    (∃ n, Asi.evaluate n p s = some (c,t)) ↔ Trace (compile p) s c t := by
  constructor
  · rintro ⟨n,ok⟩
    exact complete.mp (Asi.sound ok)
  · intro run
    obtain ⟨n,big⟩ := stable run
    exact ⟨n,big n (Nat.le_refl _)⟩

theorem unique {d : Asi.Completion}
    (left : Asi.Runs p s c t) (right : Asi.Runs p s d u) : c = d ∧ t = u :=
  Flow.Runs.deterministic (runs left) (runs right)

end JsProof.JSCert.Registered.AsiMachine
