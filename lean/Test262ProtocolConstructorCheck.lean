import Test262ProtocolNew

/-! The same function is first tested as a newTarget by the harness
and then invoked as a constructor. Both paths reject without entering
the method. The latter is the source of the asserted TypeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ProtocolConstructor
open ProtocolSymbols

structure Program where
  probe : Method
  answer : Bool
  target : Target
  deriving Lean.ToExpr

def check (p : Program) :=
  decide (p.probe = p.target.method ∧ p.answer = Constructors.isConstructor (.method p.probe.entry))

def Verified (p : Program) :=
  p.probe = p.target.method ∧
    (∀ call, Lookup p.probe (initial p.probe) call ∧ ReadTarget call p.target) ∧
    Constructors.reflectConstructGate .ordinary (.method p.probe.entry) = .invalidNewTarget ∧
    Constructors.HelperReturns (.method p.probe.entry) p.answer ∧
    ¬ Constructors.Constructible (.method p.probe.entry) ∧
    ∀ now start, Constructors.EvaluateNew [p.probe.entry] now p.target.attempt start
      .typeError start

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  obtain ⟨eq,answer⟩ := of_decide_eq_true ok
  refine ⟨eq,fun call => ⟨ProtocolSymbols.lookup _ call,read_target _ _⟩,
    Constructors.reflect_rejects _,?_,Constructors.method_not_constructor _,?_⟩
  · rw [answer]
    exact Constructors.helper_false _
  · rw [eq]
    exact rejection _

end JsProof.Test262.ProtocolConstructor
