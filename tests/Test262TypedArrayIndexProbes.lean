import Test262TypedArrayIndex
import Test262Reflexivity

/-! Receiver identity, effect order and non-canonical keys. The getter
throws the original receiver, after changing an external counter. All
observations are checked both before and after a detach. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayIndex.Probes
open Objects TypedArrays DataViews

inductive Seen where
  | present | missing | throws
  deriving Repr, DecidableEq

private def trap : Calls Nat := fun id self args h =>
  if id = 2 ∧ args = [] then (.throwValue self,{h with extra := h.extra+1})
  else (.typeError,h)

private def exercise (label : String) (detached : Bool) : Option Seen := do
  let key : Key := if label == "@" then .symbol 1 else .string (Assignments.ascii label)
  let h : Heap Nat := ⟨[{prototype := some 1},
    {properties := [(key,.accessor (some 2) none true true)]},{},{},{}],0⟩
  let cap := if detached then Capacity.detached else .live 1
  let a : Snapshot := ⟨⟨0,⟨.int8,4,0,some 1⟩,cap⟩,true,zeros⟩
  let own ← inspect a h key
  let found ← has a h key 4
  let result ← fetch trap a h key (.object 3) 4
  let z := Value.primitive (.number .posZero)
  if own = some (.fresh z) ∧ found ∧ result = (.normal z,h) then return .present
  if own = none ∧ ¬found ∧ result = (.normal .undef,h) then return .missing
  if own = none ∧ found ∧ result = (.throwValue (.object 3),{h with extra := 1})
    then return .throws
  none

private def probe (label : String) (before after : Seen) :=
  decide (exercise label false = some before ∧ exercise label true = some after)

theorem number : probe "0" .present .missing = true := by kernel_rfl

theorem minus : probe "-0" .missing .missing = true := by kernel_rfl

theorem fraction : probe "1.1" .missing .missing = true := by kernel_rfl

theorem positive : probe "1" .missing .missing = true := by kernel_rfl

theorem not_number : probe "NaN" .missing .missing = true := by kernel_rfl

theorem infinity : probe "Infinity" .missing .missing = true := by kernel_rfl

theorem symbol : probe "@" .throws .throws = true := by kernel_rfl

theorem positive_sign : probe "+1" .throws .throws = true := by kernel_rfl

theorem leading_zero : probe "00" .throws .throws = true := by kernel_rfl

theorem decimal_zero : probe "-0.0" .throws .throws = true := by kernel_rfl

theorem whitespace : probe " -0" .throws .throws = true := by kernel_rfl

theorem fraction_zero : probe "1.0" .throws .throws = true := by kernel_rfl

theorem small : probe "0.0000001" .throws .throws = true := by kernel_rfl

theorem large : probe "1000000000000000000000" .throws .throws = true := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Probes

#print axioms JsProof.Test262.TypedArrayIndex.Probes.number
#print axioms JsProof.Test262.TypedArrayIndex.Probes.minus
#print axioms JsProof.Test262.TypedArrayIndex.Probes.fraction
#print axioms JsProof.Test262.TypedArrayIndex.Probes.positive
#print axioms JsProof.Test262.TypedArrayIndex.Probes.not_number
#print axioms JsProof.Test262.TypedArrayIndex.Probes.infinity
#print axioms JsProof.Test262.TypedArrayIndex.Probes.symbol
#print axioms JsProof.Test262.TypedArrayIndex.Probes.positive_sign
#print axioms JsProof.Test262.TypedArrayIndex.Probes.leading_zero
#print axioms JsProof.Test262.TypedArrayIndex.Probes.decimal_zero
#print axioms JsProof.Test262.TypedArrayIndex.Probes.whitespace
#print axioms JsProof.Test262.TypedArrayIndex.Probes.fraction_zero
#print axioms JsProof.Test262.TypedArrayIndex.Probes.small
#print axioms JsProof.Test262.TypedArrayIndex.Probes.large
