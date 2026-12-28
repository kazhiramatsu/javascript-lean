import Test262WhileEvalCount
import Test262WhileAbruptEffect
import Test262WhileAbruptCatch

/-!
The eval expression obtains the loop's completed value after unlabelled break handling. For a skipped body the returned value and the original undefined var slot are compared separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open WhileLoop (Order Code Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open WhileAbrupt (Store assignment breaking tailWrite typeName literal)

inductive Work where
  | assign (value : Scalar)
  | jump (value after expectedType : Scalar)
  deriving Lean.ToExpr

structure Simple where
  order : Order
  condition : Scalar
  work : Work
  expected : Scalar
  expectedValue : Scalar
  deriving Lean.ToExpr

def Work.body : Work → WhileAbrupt.Command
  | .assign v => assignment v
  | .jump v w _ => breaking v (tailWrite w)

def Work.verify : Work → Store → Bool
  | .assign _,_ => true
  | .jump _ _ expected,s => equal (typeName (some s.after)) expected

def Simple.code (p : Simple) : Code Store := ⟨literal p.condition,p.work.body⟩

def matchSimple (p : Simple) (r : Final Store) : Bool :=
  match r.exit.finish with
  | .normal (some v) =>
    equal (r.state.before.getD .undef) p.expected && p.work.verify r.state &&
      equal v p.expectedValue
  | _ => false

def MatchedSimple (p : Simple) (r : Final Store) : Prop :=
  ∃ v, r.exit.finish = .normal (some v) ∧
    (equal (r.state.before.getD .undef) p.expected = true ∧ p.work.verify r.state = true) ∧
    equal v p.expectedValue = true

theorem matchSimple_iff : matchSimple p r = true ↔ MatchedSimple p r := by
  constructor
  · intro h
    unfold matchSimple at h
    cases eq : r.exit.finish with
    | normal v =>
      rw [eq] at h
      cases v with
      | none => cases h
      | some v => rw [Bool.and_eq_true,Bool.and_eq_true] at h;exact ⟨v,eq,h⟩
    | _ => rw [eq] at h;cases h
  · rintro ⟨_,eq,⟨x,y⟩,z⟩
    rw [matchSimple,eq];simp only [x,y,z,Bool.and_self]

def checkSimple (p : Simple) :=
  match WhileLoop.run p.order p.code [] 1 {} with
  | some r => matchSimple p r
  | none => false

def Finished (p : Simple) :=
  ∃ n r, n ≤ 1 ∧ Execution p.order p.code [] n {} r ∧ MatchedSimple p r

theorem simple_iff : checkSimple p = true ↔ Finished p := by
  constructor
  · intro h
    unfold checkSimple at h
    cases eq : WhileLoop.run p.order p.code [] 1 {} with
    | none => rw [eq] at h;cases h
    | some r =>
      obtain ⟨n,le,ran⟩ := WhileLoop.run_iff.mp eq
      rw [eq] at h
      exact ⟨n,r,le,ran,matchSimple_iff.mp h⟩
  · rintro ⟨n,r,le,ran,h⟩
    rw [checkSimple,(ran.exact 1).1.mpr le]
    exact matchSimple_iff.mpr h

theorem order_matters (v : Scalar) :
    Execution .pre ⟨literal (.bool false),assignment v⟩ [] 1 {}
      ⟨.test,.normal (some .undef),WhileAbrupt.read {}⟩ ∧
    Execution .post ⟨literal (.bool false),assignment v⟩ [] 1 {}
      ⟨.test,.normal (some v),WhileAbrupt.read (WhileAbrupt.first v {})⟩ :=
  ⟨WhileLoop.test_false (a := .primitive (.flag false)) rfl rfl,
    WhileLoop.post_test (a := .primitive (.flag false)) (t := WhileAbrupt.first v {})
      (e := .normal (some v)) rfl rfl rfl rfl⟩

inductive Program where
  | simple (p : Simple)
  | count (p : Count)
  deriving Lean.ToExpr

def check : Program → Bool
  | .simple p => checkSimple p
  | .count p => checkCount p

def Observed : Program → Prop
  | .simple p => Finished p
  | .count p => Counted p

theorem check_iff : check p = true ↔ Observed p := by
  cases p with
  | simple => exact simple_iff
  | count => exact count_iff

end JsProof.Test262.WhileEval
