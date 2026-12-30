import Test262StringReplaceConstructCreate

/-! Exact addition in the safe integer region. Reject a missing,
negative, fractional, nonfinite or out-of-range actual argument. -/
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open Values (Number)

def add (v : Objects.Value) (k : Nat) : Option Number := do
  let .primitive (.number x) := v | none
  let .natural n := ArraySearch.truncate x | none
  guard (decide (x = Number.ofNat n ∧ n+k ≤ 9007199254740991))
  return .ofNat (n+k)

def Exact (v : Objects.Value) (k : Nat) (r : Number) :=
  ∃ n, v = .primitive (.number (.ofNat n)) ∧ n+k ≤ 9007199254740991 ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    (Number.ofNat k).finiteUnits = some (false,k*2^1074) ∧
    r.finiteUnits = some (false,(n+k)*2^1074)

theorem exact_sum (ok : add v k = some r) : Exact v k r := by
  unfold add at ok
  split at ok
  next =>
    split at ok
    next n _ =>
      obtain ⟨_,guarded,done⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨value,small⟩ := of_decide_eq_true (GeneratorMeta.guarded guarded)
      cases done
      rw [value]
      have room : n+k ≤ 2^53 := Nat.le_trans small (by decide)
      exact ⟨n,rfl,small,Number.natural_exact (Nat.le_trans (Nat.le_add_right _ _) room),
        Number.natural_exact (Nat.le_trans (Nat.le_add_left _ _) room),Number.natural_exact room⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.StringReplaceConstruct
