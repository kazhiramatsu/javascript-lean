import Test262IntlSegmentIndexRead
import Test262IntlSegmentIndexCheck

/-!
Outer selection and inner conversion are independent heap projections.
Both forEach loops have an exact event list. For each choice the same
slots and genuine method are used, irrespective of locale boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlSegments (Created createdHere)

def verify (p : Program) :=
  Strings.allowed p.input &&
  match values p.input.length p.mode.source with
  | none => false
  | some xs => decide (xs.length ≤ Arrays.maxLength) && xs.all (check p.mode p.input.length)

structure Iteration (p : Program) (x : V) (xs : List V) : Prop where
  option : Choice.Accepted x
  instanceData : Created p.input
  inner : Visit.Holds xs (check p.mode p.input.length)
  assertions : ∀ value ∈ xs, Observed p.mode p.input value

structure Passed (p : Program) : Prop where
  representable : Text.Representable p.input
  outer : Visit.Holds granularities Choice.valid
  conversion : Ordered p.input.length
  checks : ∃ xs, Evaluated p.input.length p.mode.source xs ∧
    xs.length = p.mode.source.length ∧
    ∀ x ∈ granularities, Iteration p x xs

theorem Evaluated.length {n es xs} (made : Evaluated n es xs) :
    xs.length = es.length := by
  induction made with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Strings.allowed_iff] at ok
  obtain ⟨valid,ok⟩ := ok
  refine ⟨valid,Visit.traversal (by decide) Choice.all,ordered _,?_⟩
  cases read : values p.input.length p.mode.source with
  | none => rw [read] at ok;cases ok
  | some xs =>
    rw [read] at ok
    change (decide (xs.length ≤ Arrays.maxLength) && xs.all _) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    have done := evaluated read
    refine ⟨xs,done,done.length,?_⟩
    intro g member
    refine ⟨Choice.accepted ((checked_all ..).mp Choice.all _ member),
      createdHere _,Visit.traversal ok.1 ok.2,?_⟩
    intro v hit
    exact observed ((checked_all ..).mp ok.2 v hit)

theorem pairs (m : Mode) : granularities.length * m.source.length =
    if m = .outside then 56 else 32 := by cases m <;> kernel_rfl

end JsProof.Test262.IntlSegmentIndex
