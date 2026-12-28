import ObjectArrayCreate
import ObjectRules
import Test262ClassicForEmptyScope

/-!
The right operand of in is a dense literal array. Resolve the numeric left operand to a canonical decimal property key. Search checks an own descriptor without loading or coercing its payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForInEval
open JsProof.Objects (Found Heap Search)
open JsProof.Objects.Arrays (maxLength)
open JsProof.Objects.Assign (indexKey)
open ClassicForEmpty (evalVar eval_existing)
open ClassicForDeep (Cell)
open ForOf (Scalar)

def number (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def entries (xs : List Nat) : Objects.Arrays.Slots :=
  xs.map fun n => some (number n)

def create (xs : List Nat) : Option (Heap Unit) := do
  let o ← Objects.Arrays.literal (some 1) (entries xs)
  pure ⟨[o,Objects.Arrays.build (some 2) 0 [],{}],()⟩

/-- Deliberately require a hit in the first object. Missing own
keys are unsupported, since inheritance can change the result. -/
def contains (h : Heap Unit) (n : Nat) : Bool :=
  decide (n ≤ 1000) && (Objects.search h 0 (indexKey n) 1).any Option.isSome

structure Present (h : Heap Unit) (n : Nat) : Prop where
  small : n ≤ 1000
  exactValue : ClassicForUpdate.Exact n
  key : (indexKey n).arrayIndex = some n
  path : ∃ d, Search h 0 (indexKey n) 1 (some ⟨0,d⟩)

theorem contains_iff {h n} : contains h n = true ↔ Present h n := by
  rw [contains,Bool.and_eq_true]
  constructor
  · rintro ⟨small,hit⟩
    have short := of_decide_eq_true small
    refine ⟨short,Values.Number.natural_exact (Nat.le_trans short (by decide)),
      Objects.Arrays.indexKey_parses (Nat.lt_of_le_of_lt short (by decide)),?_⟩
    cases searched : Objects.search h 0 (indexKey n) 1 with
    | none => rw [searched] at hit;cases hit
    | some answer =>
      cases answer with
      | none => rw [searched] at hit;cases hit
      | some found =>
        have path := Objects.search_iff.mpr searched
        cases path with
        | own a b => exact ⟨_,.own a b⟩
        | parent _ _ _ parent => cases parent
  · intro p
    obtain ⟨d,seen⟩ := p.path
    rw [seen.run]
    exact ⟨decide_eq_true p.small,rfl⟩

theorem Present.independent {h n} (p : Present h n) {other : Heap Unit}
    (same : other.node 0 = h.node 0) : Present other n := by
  refine ⟨p.small,p.exactValue,p.key,?_⟩
  obtain ⟨d,s⟩ := p.path
  cases s with
  | own node found => exact ⟨_,.own (same.trans node) found⟩
  | parent _ _ _ parent => cases parent

inductive Query where
  | binding | literal (n : Nat) | declare (n : Nat)
  deriving Lean.ToExpr

def index (v : Scalar) : Query → Option Nat
  | .binding => match v with
    | .num n => some n
    | _ => none
  | .literal n | .declare n => some n

structure Outcome where
  completion : Scalar
  caller : Scalar
  deriving DecidableEq

def after (strict : Bool) (old : Scalar) : Query → Outcome
  | .declare _ => ⟨.undef, if strict then old else .bool true⟩
  | _ => ⟨.bool true,old⟩

/-- The declaration has an empty completion which PerformEval
normalizes to undefined. The stored Boolean remains observable. -/
theorem declared (strict : Bool) (old : Scalar) (n : Nat) :
    let r := after strict old (.declare n)
    let site := evalVar strict (.own false old)
    (site.holding (.bool true)).global = .own false r.caller ∧
    (site.holding (.bool true)).read = some (.bool true) ∧ r.completion = .undef :=
  ⟨eval_existing strict false old (.bool true),
    (ClassicForEmpty.resolve _ strict _ .undef).1,rfl⟩

end JsProof.Test262.ClassicForInEval
