import Test262RegexpFlagWriteProbe

/-! Verify property ownership, observation before a write probe, the
helper outcome, then a final observation on the same receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagWrite
open Values (Datum)
open Objects
open StringFlags (initial prototype origin create)
open RegExpFlags (Flag)

structure Program where
  f : Flag
  present : Bool
  rx : RegexpTerm.Pattern
  writable : Bool
  trial : Datum
  expected : Option Bool
  deriving Repr, Lean.ToExpr

def Program.answer (p : Program) : Bool := p.rx.flags.contains p.f.unit

def check (p : Program) :=
  p.rx.valid && p.present && decide
    (Harness.same (.flag p.answer) p.trial = p.writable ∧ p.expected.getD p.answer = p.answer)

def Verified (p : Program) :=
  RegexpTerm.Disjunction p.rx.body ∧ RegexpFlagAccess.Admissible p.rx.flags ∧
  initial.heap.node prototype = some origin ∧ (origin.own p.f.key).isSome = p.present ∧
  ∀ r, RegexpFlagAccess.Standard r →
    let (i,t) := create r p.rx.flags
    r.heap.node i = none ∧ t.heap.node i = some StringFlags.literal ∧
    StringFlags.original t.scope i = some p.rx.flags ∧
    Probe t i p.f (.flag p.answer) p.trial p.writable ∧
    Harness.same (.flag p.answer) (.flag (p.expected.getD p.answer)) = true

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨valid,present⟩ := ok.1
  obtain ⟨pattern,codes⟩ := RegexpTerm.sound valid
  refine ⟨pattern,codes,RegexpFlagAccess.standard,?_,?_⟩
  · rw [StringFlags.native,present]; rfl
  · intro r std
    have fresh := StringFlags.fresh r p.rx.flags
    refine ⟨fresh.1,fresh.2.1,fresh.2.2.1,?_,?_⟩
    · rw [← ok.2.1]
      exact probe std _ _ _
    · rw [ok.2.2,Harness.same_iff]

end JsProof.Test262.RegexpFlagWrite
