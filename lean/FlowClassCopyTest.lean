import FlowClassCopyVerify

/-! Thread the heap from every assertion into the next, including the
    writes performed by getters and the destructive property helper. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

def compare (op : Observation) (expected : V) : Command Unit :=
  (observe op).bind fun actual =>
    if Properties.same actual expected then .done () else .blocked "value mismatch"

theorem compare_effect (x v s) :
    effect (compare x v) s = (CopyScripts.compare s x v).map unitAt := by
  rw [compare,sequence,observation_effect,CopyScripts.compare]
  cases x.eval s with
  | none => rfl
  | some result =>
    rcases result with ⟨actual,u⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases Properties.same actual v <;> rfl

def test : Test → Command Unit
  | .same x lit => compare x lit.eval
  | .identical x name => .read fun s =>
    Flow.Linear.fetch (s.lookup name) fun id => compare x (.object id)
  | .compare expected => .read fun s =>
    if s.extra.log = some (expected.map Literal.eval) then .done ()
    else .blocked "log mismatch"
  | .verify name p => .read fun s =>
    Flow.Linear.fetch (s.lookup "obj") fun i =>
      Flow.Linear.fetch (expectation p) fun n => verify i name (num n) (trial n)

theorem test_effect (x s) : effect (test x) s = (Test.eval s x).map unitAt := by
  cases x with
  | same => exact compare_effect ..
  | identical x name =>
    rw [test,effect,Flow.Linear.lookup,Test.eval]
    cases s.lookup name with
    | none => rfl
    | some _ => exact compare_effect ..
  | compare expected =>
    rw [test,effect,Test.eval]
    by_cases ok : s.extra.log = some (expected.map Literal.eval)
    · rw [ite_eq_left ok,ite_eq_left ok]; rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl
  | verify name p =>
    rw [test,effect,Flow.Linear.lookup,Test.eval]
    cases s.lookup "obj" with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases expectation p with
      | none => rfl
      | some n => exact verify_effect ..

theorem test_iff {x} : Runs machine (test x) h () t ↔ Holds h x t :=
  (after_iff (test_effect ..)).trans (CopyScripts.test_iff ..)

def tests := Flow.Series.compile test

theorem tests_effect (s xs) :
    effect (tests xs) s = (runTests s xs).map unitAt :=
  series (run := Test.eval) test_effect (fun _ => rfl) (fun _ _ _ => rfl) s xs

theorem tests_iff {xs} : Runs machine (tests xs) h () t ↔ Checked h xs t :=
  (after_iff (tests_effect ..)).trans (CopyScripts.tests_iff ..)

theorem append_tests {xs ys} : Runs machine (tests (xs ++ ys)) h () t ↔
    ∃ u, Runs machine (tests xs) h () u ∧ Runs machine (tests ys) u () t :=
  Flow.Series.append

end JsProof.Test262.CopyScripts.CopyFlow
