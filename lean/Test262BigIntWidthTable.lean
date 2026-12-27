import Test262Globals
import Test262BigIntTruncate

/-! The two width functions are the length-two methods in the
standard intrinsic table. The type checks do not supply their own
definitions of the BigInt global or its methods. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth

def Kind.key : Kind → String
  | .signed => "asIntN"
  | .unsigned => "asUintN"

def lookup (name : String) : Option Kind :=
  if name = "asIntN" then some .signed else
  if name = "asUintN" then some .unsigned else none

theorem lookup_iff : lookup key = some k ↔ key = k.key := by
  constructor
  · intro ok
    unfold lookup at ok
    split at ok
    next yes => cases ok; exact yes
    next =>
      split at ok
      next yes => cases ok; exact yes
      next => cases ok
  · intro name;cases name;cases k <;> rfl

def Methods : Prop := Properties.intrinsicArity "BigInt" = some 1 ∧
  ∀ k : Kind, Properties.Method.mk ["BigInt"] k.key k.key 2 ∈ Properties.standard "BigInt"

theorem standard : Methods := by
  refine ⟨rfl,?_⟩
  intro k
  cases k with
  | signed => exact .head _
  | unsigned => exact .tail _ (.head _)

end JsProof.Test262.BigIntWidth
