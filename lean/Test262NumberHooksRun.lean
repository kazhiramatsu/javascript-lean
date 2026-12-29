import Test262NumberHooksAbrupt

/-!
The abrupt script binds the four conversion requests and both receiver definitions to their execution. Operational postconditions cover observable reads, exceptions and allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects

inductive Program where
  | fallback (m : Methods) (expected : Nat)
  | denial (m : Methods)
  | abrupt (a b : Methods) (sequence : List Invocation)
  deriving Repr, DecidableEq, Lean.ToExpr

def approved : Program → Bool
  | .fallback m n => returns m (.ofNat n)
  | .denial m => denied m
  | .abrupt a b qs => decide (a = first ∧ b = second ∧ qs = requests)

def Runs : Program → Prop
  | .fallback m n => Returns m (.ofNat n)
  | .denial m => Denied m
  | .abrupt a b qs =>
    a = first ∧ b = second ∧ qs = requests ∧
    ∀ create, Executes create (initial a b) qs [16,17,18,19] finalHeap

theorem approved_iff : approved p = true ↔ Runs p := by
  cases p with
  | fallback => exact returns_iff
  | denial => exact denied_iff
  | abrupt =>
    rw [approved,decide_eq_true_eq,Runs]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,four⟩
    · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩

def Post : Program → Prop
  | .fallback m n => ∃ t, Coerced .left m (initial m {}) (.normal (.ofNat n),t) ∧
      t.extra = order .left m ∧ t.nodes.length = (initial m {}).nodes.length + allocated m
  | .denial m => ∀ retry, calls retry m = [initial m {}] ∧
      ∃ h, Coerced .left m (initial m {}) (.typeError,h) ∧
      h.extra = [⟨.left,.value⟩,⟨.left,.string⟩] ∧ h.nodes.length = 18 ∧ Native h
  | .abrupt a b qs => ∀ create, Executes create (initial a b) qs [16,17,18,19] finalHeap ∧
      finalHeap.nodes.length = (initial a b).nodes.length + qs.length

theorem Runs.post (ok : Runs p) : Post p := by
  cases p with
  | fallback => exact Returns.effects ok
  | denial => exact Denied.once ok
  | abrupt => exact fun create => ⟨ok.2.2.2 create,(ok.2.2.2 create).no_wrapper⟩

end JsProof.Test262.NumberHooks
