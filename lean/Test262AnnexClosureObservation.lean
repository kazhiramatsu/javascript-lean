import Test262AnnexClosureHistory

/-!
The executable decision is justified by universal postconditions. The successful calls are linked to the three source checks and to the nontrivial fact that the temporary alias has been overwritten while the surviving alias remains callable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open AnnexEval (V Literal)
open GeneratorMeta (key)

structure Program where
  closure : Closure
  firstResult : Literal
  finalCell : Literal
  aliasResult : Literal
  deriving Lean.ToExpr

def check (q : Program) := decide
  (q.closure.output = q.firstResult.value ∧
   q.closure.assigned = q.finalCell.value ∧
   q.closure.output = q.aliasResult.value)

/-- One warm-up invocation, two further calls interleaved with the real
source assertions, and their exact binding updates. -/
structure Observed (q : Program) : Prop where
  created : create q.closure = some q.closure.realm
  captured : capture q.closure q.closure.realm = some (preserved q.closure)
  original : Called q.closure .original (fresh q.closure)
    (q.closure.output,once q.closure)
  throughFirst : Called q.closure .initialBV (once q.closure)
    (q.firstResult.value,settled q.closure)
  readBack : AnnexEval.own (globals (settled q.closure)) "currentBV" = some q.finalCell.value
  throughSaved : Called q.closure .saved (settled q.closure)
    (q.aliasResult.value,settled q.closure)
  exhausted : ∀ out, ¬Called q.closure .initialBV (settled q.closure) out
  reusable : ∀ n, Repeats q.closure n (settled q.closure) (settled q.closure)

theorem check_iff {q} : check q = true ↔ Observed q := by
  rw [check,decide_eq_true_eq]
  constructor
  · rintro ⟨one,cell,last⟩
    refine ⟨created _,captured _,call_iff.mp (first _),?_,?_,?_,consumed _,stable _⟩
    · rw [← one]
      exact call_iff.mp (via_snapshot _)
    · rw [← cell]
      rfl
    · rw [← last]
      exact call_iff.mp (via_saved ..)
  · intro ok
    exact ⟨(called_result ok.throughFirst).1.symm,
      Option.some.inj ok.readBack,(called_result ok.throughSaved).1.symm⟩

end JsProof.Test262.AnnexClosure
