import Test262ChainRejectionSteps

/-! Relate all callbacks to independent statement rules, including failure paths, before using the queue theorem. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

/-- The result capability of asyncTest is resolved in either callback.
A rejection calls $DONE with exactly one argument, even for undefined. -/
inductive Resume (p : Program) (f : Nat) (s : Data) :
    Async.Job Tag → Data → Effects → Prop
  | success (v) : Resume p f s (.done,.fulfilled v)
      {s with completions := s.completions ++ [[]]} [.settle 3 Async.unitResult]
  | failure (e) : Resume p f s (.done,.rejected e)
      {s with completions := s.completions ++ [[e]]} [.settle 3 Async.unitResult]
  | passed {tag v t ops} : tag ≠ .done → v = expected p tag →
      Continue p f {s with actual := s.actual ++ [v]} tag t ops →
      Resume p f s (tag,.fulfilled (.scalar v)) t ops
  | failed {tag v} : tag ≠ .done → v ≠ expected p tag →
      Resume p f s (tag,.fulfilled (.scalar v)) {s with actual := s.actual ++ [v]}
        [.settle 1 (.rejected (.testError 0))]
  | abrupt {tag} (e) : tag ≠ .done →
      Resume p f s (tag,.rejected e) s [.settle 1 (.rejected e)]

variable {p : Program} {f : Nat} {s t : Data} {tag : Tag} {ops : Effects} {j : Async.Job Tag}

theorem compare (other : tag ≠ .done) (v : Datum) :
    reactBody p f s (tag,.fulfilled (.scalar v)) =
      (if Harness.same v (expected p tag) then
        advance p f {s with actual := s.actual ++ [v]} tag
      else some ({s with actual := s.actual ++ [v]},[.settle 1 (.rejected (.testError 0))])) := by
  cases tag <;> first | rfl | exact False.elim (other rfl)

theorem reject (other : tag ≠ .done) (e : Async.Value) :
    reactBody p f s (tag,.rejected e) = some (s,[.settle 1 (.rejected e)]) := by
  cases tag <;> first | rfl | exact False.elim (other rfl)

theorem resume_iff :
    reactBody p f s j = some (t,ops) ↔ Resume p f s j t ops := by
  constructor
  · intro run
    obtain ⟨k,r⟩ := j
    by_cases final : k = .done
    · subst k
      cases r with
      | fulfilled => cases run; exact .success _
      | rejected => cases run; exact .failure _
    · cases r with
      | rejected e =>
        rw [reject final] at run
        cases run
        exact .abrupt e final
      | fulfilled v =>
        cases v with
        | scalar v =>
          rw [compare final] at run
          by_cases same : v = expected p k
          · rw [ite_eq_left ((Harness.same_iff _ _).mpr same)] at run
            exact .passed final same (continue_iff.mp run)
          · rw [ite_eq_right (fun eq => same ((Harness.same_iff _ _).mp eq))] at run
            cases run
            exact .failed final same
        | _ => cases k <;> first | exact False.elim (final rfl) | cases run
  · intro h
    cases h with
    | success | failure => rfl
    | passed other same step =>
      rw [compare other,ite_eq_left ((Harness.same_iff _ _).mpr same)]
      exact continue_iff.mpr step
    | failed other diff =>
      rw [compare other,ite_eq_right (fun eq => diff ((Harness.same_iff _ _).mp eq))]
    | abrupt e other => exact reject other e

def Specification (p : Program) : PromiseSpec.Client Tag Data where
  start := Begin p
  react f s j t ops := ∃ y, Resume p f s j y ops ∧ t = {y with order := s.order ++ [j.1]}
  accept d := d.actual = [p.a,p.d,p.xExpected,p.yExpected,p.e] ∧
    d.order = [.a,.d,.x,.y,.e,.done] ∧ d.completions = [[]] ∧ d.handles.map Prod.snd = [0,4,6,8]

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (Specification p) := by
  refine ⟨fun _ _ => begin_iff,?_,fun _ => decide_eq_true_iff⟩
  intro f s j t ops
  change react p f s j = some (t,ops) ↔ _
  unfold react
  constructor
  · intro h
    obtain ⟨⟨y,_⟩,run,eq⟩ := Objects.Assign.map_some h
    cases eq
    exact ⟨y,resume_iff.mp run,rfl⟩
  · rintro ⟨y,ok,rfl⟩
    rw [resume_iff.mpr ok]
    rfl

end JsProof.Test262.ChainRejection
