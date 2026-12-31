import Test262DatePrototypeRootRead

/-! Resolve both observations in the same immutable heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePrototypeRoot
open Objects
open DatePeerCopy (ctor original descriptor fn)
open GeneratorMeta (key V)

def check (p : Program) :=
  decide (HasInstance.run ops initial (.object 0) (.object 1) =
    some (.normal p.test,initial)) &&
  decide (Objects.get call initial 1 Prototypes.legacyKey (.object 1) 2 =
    some (.normal p.expected,initial))

structure Verified (p : Program) : Prop where
  links : Resolved
  observed : HasInstance.ResultOf ops initial (.object 0) (.object 1)
    (.normal p.test,initial)
  parent : Get call initial 1 Prototypes.legacyKey (.object 1) 2 (.normal p.expected,initial)
  exactResult : p.test = false ∧ p.expected = .object 3

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have test := HasInstance.run_iff.mp (of_decide_eq_true a)
  have getter := get_iff.mpr (of_decide_eq_true b)
  refine ⟨resolved,test,getter,?_⟩
  have eq := HasInstance.deterministic test membership.1
  have parent := (get_iff.mp getter).symm.trans (get_iff.mp inherited.1)
  exact ⟨Objects.Completion.normal.inj (congrArg Prod.fst eq),
    Objects.Completion.normal.inj (congrArg Prod.fst (Option.some.inj parent))⟩

end JsProof.Test262.DatePrototypeRoot
