import Test262ArgumentEscapeSyntax
import NumberOrder

/-! A successful index lookup on the actual list is a read of the
returned object, including its descriptor and post-state. The callee
and iterator slots cannot alias a bounded array index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

theorem slot {strict : Bool} {vs : List V} {i : Nat}
    (small : vs.length ≤ Arrays.maxLength) (index : i < Arrays.maxLength) :
    (ArgumentProbes.localObject strict vs).own (Assign.indexKey i) =
      (Arguments.atIndex vs i).map Descriptor.fresh := by
  have ne : Assign.indexKey i ≠ ArgumentScripts.calleeKey := by
    intro eq
    have someIdx := Arrays.indexKey_parses index
    rw [eq] at someIdx
    cases someIdx
  rw [ArgumentProbes.localObject,ArgumentScripts.own_other ne (by intro eq; cases eq),
    Arguments.initial_index _ _ _ small index]

theorem read_index {vs : List V} {i : Nat} {v : V}
    (small : vs.length ≤ Arrays.maxLength) (index : i < Arrays.maxLength)
    (hit : Arguments.atIndex vs i = some v) (strict : Bool) :
    ArgumentProbes.read (ArgumentProbes.activation strict vs) ArgumentProbes.arg (Assign.indexKey i)
      = some (.normal v,ArgumentProbes.activation strict vs) := by
  have own := slot (strict := strict) small index
  rw [hit] at own
  exact ArgumentProbes.read_local (d := .fresh v) own

theorem test_exact {i stop : Nat} (a : i ≤ Arrays.maxLength) (b : stop ≤ Arrays.maxLength) :
    (Number.ofNat i).lt (Number.ofNat stop) = decide (i < stop) :=
  Number.natural_lt (Nat.le_trans a (by decide)) (Nat.le_trans b (by decide))

theorem increment_exact {i : Nat} (a : i < Arrays.maxLength) :
    (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074) := by
  refine ⟨Number.natural_exact (Nat.le_trans (Nat.le_of_lt a) (by decide)),?_⟩
  rw [Number.natural_exact (Nat.le_trans a (by decide)),Nat.succ_mul]

end JsProof.Test262.ArgumentEscape
