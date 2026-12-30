import Test262RegExpFoldClassInvoke

/-! Check both editions independently. Each run starts in the same
fresh realm since no reference or mutable state escapes an assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldClass
open Objects
open Values (Text)
open RegExpSimple (Edition Atom)
open RegExpUnicodeRows (Query Checked)
open TypedArrayBrands (Tokens Reader)

def Group.check (g : Group) :=
  g.pattern.accepted && RegExpUnicode.checked g.query.subject &&
    match term g.pattern.source with
    | none => false
    | some a => (execute .v16 a g).isSome && (execute .v17 a g).isSome

def Group.Passed (g : Group) :=
  (g.pattern.flags = [105,117] ∨ g.pattern.flags = [117,105]) ∧
    Text.Valid g.pattern.source ∧ Text.Valid g.query.subject ∧
    ∃ a, term g.pattern.source = some a ∧ ∀ e, Satisfies e a g

theorem passed {g : Group} (ok : g.check = true) : g.Passed := by
  obtain ⟨valid,runs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pattern,subject⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨flags,raw⟩ := Bool.and_eq_true_iff.mp pattern
  refine ⟨of_decide_eq_true flags,RegExpUnicode.valid raw,RegExpUnicode.valid subject,?_⟩
  cases compiled : term g.pattern.source with
  | none => rw [compiled] at runs; cases runs
  | some a =>
    rw [compiled] at runs
    obtain ⟨old,now⟩ := Bool.and_eq_true_iff.mp runs
    refine ⟨a,rfl,?_⟩
    intro e
    cases e with
    | v16 => exact satisfies old
    | v17 => exact satisfies now

def check (p : Program) := p.all Group.check
def Verified (p : Program) := ∀ g ∈ p, g.Passed

theorem verified (ok : check p = true) : Verified p := by
  induction p with
  | nil => intro _ no; cases no
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x member
    cases member with
    | head => exact passed head
    | tail _ prior => exact ih tail x prior

end JsProof.Test262.RegExpFoldClass
