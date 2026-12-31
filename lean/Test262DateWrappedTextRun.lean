import Test262DateWrappedTextRead

/-! Acceptance is complete for the stated canonical UTC grammar and
the permitted integer/NaN expectation for which conversion is proved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateWrappedText
open Objects Dates
open Values (Text)
open BoxedBrand (State Receiver freshId)
open GeneratorMeta (key V)

def check (p : Program) :=
  (Receiver.string p.units).valid && decide (Canonical.parse p.units = some p.expected)

structure Verified (p : Program) : Prop where
  valid : (Receiver.string p.units).valid = true
  execution : Converted p.units p.expected
  comparison : ∀ e, Converted p.units e →
    DateValueSlot.invoke (result p.units e) (index p.units) =
      some (.primitive (.number (Canonical.number e)),result p.units e) ∧
    Values.Number.sameValue (Canonical.number e) (Canonical.number p.expected) = true

theorem verified (h : check p = true) : Verified p := by
  obtain ⟨box,num⟩ := Bool.and_eq_true_iff.mp h
  have got := converted box (of_decide_eq_true num)
  refine ⟨box,got,?_⟩
  intro e out
  have eq := Canonical.unique out.parsed got.parsed
  refine ⟨?_,(Values.Number.sameValue_iff _ _).mpr (congrArg Canonical.number eq)⟩
  cases e <;> exact out.value

theorem check_iff {p : Program} : check p = true ↔ Verified p :=
  ⟨verified,fun pass => Bool.and_eq_true_iff.mpr
    ⟨pass.valid,decide_eq_true pass.execution.parsed.exec⟩⟩

theorem unique {s : Text} {e f : Epoch} (a : Converted s e) (b : Converted s f) :
    e = f := Canonical.unique a.parsed b.parsed

theorem disagrees {p : Program} (other : Converted p.units e)
    (wrong : e ≠ p.expected) : ¬ Verified p := fun ok =>
  wrong (unique other ok.execution)

end JsProof.Test262.DateWrappedText
