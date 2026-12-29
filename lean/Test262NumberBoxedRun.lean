import Test262NumberBoxedJoin
import Test262NumberHooksCatch

/-!
Assertions are independent in the admitted fragment. Each custom object is declared at a new global binding and read once. Its conversion sees no closures or references to earlier objects. All Number results use SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberBoxed
open JsProof.Values JsProof.Objects
open NumberHooks (V)


inductive Input where
  | box (b : Box)
  | array (xs : List Nat)
  | literal (name : String) (definition : NumberHooks.Methods)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Check where
  input : Input
  expected : Number
  deriving Repr, Lean.ToExpr

abbrev Program := List Check

def agrees (n : Number) : Input → Bool
  | .box b => b.result.sameValue n
  | .array xs => decide (Dense.output xs = some n)
  | .literal _ m => NumberHooks.returns m n

def Success (n : Number) : Input → Prop
  | .box b => Unboxed b n
  | .array xs => Dense.Finished xs n
  | .literal _ m => NumberHooks.Returns m n

theorem agrees_iff : agrees n x = true ↔ Success n x := by
  cases x with
  | box => rw [agrees,Success,Number.sameValue,decide_eq_true_eq,unboxed_iff]
  | array => rw [agrees,Success,decide_eq_true_eq,Dense.output_iff]
  | literal => exact NumberHooks.returns_iff

def approved : Program → Bool
  | [] => true
  | c::cs => agrees c.expected c.input && approved cs

def Runs (p : Program) := ∀ q ∈ p, Success q.expected q.input

theorem approved_iff : approved p = true ↔ Runs p := by
  induction p with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons h t ih =>
    rw [approved,Bool.and_eq_true,agrees_iff,ih]
    constructor
    · rintro ⟨yes,later⟩ q hit
      cases hit with
      | head => exact yes
      | tail _ mem => exact later q mem
    · exact fun a => ⟨a h (.head _),fun x m => a x (.tail _ m)⟩

theorem Runs.order (ok : Runs p) (hit : Check.mk (.literal name m) n ∈ p) :
    ∃ h, NumberHooks.Coerced .left m (NumberHooks.initial m {}) (.normal n,h) ∧
      h.extra = NumberHooks.order .left m ∧
      h.nodes.length = (NumberHooks.initial m {}).nodes.length + NumberHooks.allocated m :=
  NumberHooks.Returns.effects (ok _ hit)

end JsProof.Test262.NumberBoxed
