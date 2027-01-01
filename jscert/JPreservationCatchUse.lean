import JPreservationCatchInitial
import JPreservationEquivalence

/-! Catch preservation and the two concrete initial-state regressions. -/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {s c body k v t p u q f w r : T} {n : Nat} {cx : Ctx}

theorem binding_agreement (original corrected : Input)
    (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) (o : Out) :
    let j := Judgment.expr (openStore typed) cx (commandOf h) o
    (Derives original j ↔ Execution.Derives corrected j) ∧
    (Execution.Derives corrected j ↔ o.val = normalOut (written s n k v) emptyRV) := by
  have old := bind_iff (reference_projects original) h typed o
  have new := bind_iff (execution_projects corrected) h typed o
  exact ⟨old.trans new.symm,new⟩

theorem recover_effect (cfg : Input) (first : Effect cfg s c body t (result "throw" v))
    (alloc : Allocation t n) (key : Name k) (hv : Value t v) (valid : Canonical v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Effect cfg s c (recover body k p f) w r :=
  compose (execution_projects cfg) first alloc key hv valid handler cleanup

theorem initial_shadow (cfg : Input) (abrupt : Bool) :
    ∃ o : Out, Execution.Derives cfg (trial abrupt o) ∧
      Certified (trial abrupt o) initial initialCtx.val twice (thrown abrupt) ∧
      Shadowed initial (o.val.atN 0) 1 x.val ∧ o.val.atN 0 ≠ initial ∧ o.val.atN 0 ≠ once ∧
      (∀ y : Out, Execution.Derives cfg (trial abrupt y) → y = o) :=
  trial_unique (execution_projects cfg) abrupt

theorem opposite_rejected (cfg : Input) (abrupt : Bool) (o : Out)
    (wrong : o.val = expected (!abrupt)) : ¬Execution.Derives cfg (trial abrupt o) :=
  wrong_exit (execution_projects cfg) abrupt o wrong

end JsProof.JSCert.Typed.Invariant.Catch
