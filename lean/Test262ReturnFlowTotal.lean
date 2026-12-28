import Test262ReturnFlowSum

/-!
On every safe range the boundary index fixes the number of comparisons. Too little fuel is inconclusive. Sufficient fuel yields a return of undefined with the exact preceding triangular sum.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (V)
open JumpSum (triangle sums State)

structure Total where
  limit : Nat
  before : Nat
  expected : Nat
  message : Values.Text
  deriving Lean.ToExpr

def Total.task (p : Total) : JumpSum.Program :=
  ⟨p.limit,.stopAfter p.before,p.expected,p.message⟩

def Total.endOf (p : Total) := sums p.before

def Total.action (p : Total) (fuel : Nat) : TryFlow.Action State V :=
  (machine p.limit p.before).run fuel true .undef

theorem total_trace {p : Total} (safe : JumpSum.Safe p.task) :
    TryLoop.Trace (machine p.limit p.before) (p.before+1) true .undef ⟨1,0⟩
      (.returned .undef,p.endOf) :=
  prior safe.2.1 (Nat.le_trans (Nat.le_succ _) safe.1) safe.2.2.1
    p.before 0 (Nat.zero_add _) _

theorem total_exact {p : Total} (safe : JumpSum.Safe p.task) (fuel : Nat) :
    invoke .undef (p.action fuel) ⟨1,0⟩ =
      if p.before+1 ≤ fuel then some (.ok .undef,p.endOf) else none := by
  unfold invoke Total.action
  rw [(total_trace safe).exact fuel]
  split <;> rfl

def checkTotal (p : Total) := JumpSum.check p.task

structure TotalDone (p : Total) : Prop where
  safe : JumpSum.Safe p.task
  trace : TryLoop.Trace (machine p.limit p.before) (p.before+1) true .undef ⟨1,0⟩
    (.returned .undef,p.endOf)
  call : Invocation .undef (p.action (p.before+1)) ⟨1,0⟩ (.ok .undef) p.endOf
  visible : JumpSum.compare p.task p.endOf = true
  answer : triangle p.before = p.expected

theorem checkTotal_iff {p} : checkTotal p = true ↔ TotalDone p := by
  constructor
  · intro h
    obtain ⟨safe,_,visible,_⟩ := JumpSum.check_iff.mp (show JumpSum.check p.task = true from h)
    have called := total_exact (p := p) safe (p.before+1)
    rw [ite_eq_left (Nat.le_refl _)] at called
    exact ⟨safe,total_trace safe,invoke_iff.mp called,visible,(JumpSum.agrees safe).mp visible⟩
  · intro done
    have old := JumpSum.full done.safe
    exact JumpSum.check_iff.mpr ⟨done.safe,old,done.visible,old.exact⟩

end JsProof.Test262.ReturnFlow
