import Test262AsyncWithMaskRun

/-!
Each matching trace determines the exact list of ordinary values, the callback count and the final lexical count. Marker constructors keep call and count observations distinct from ordinary value comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open GeneratorMeta (V num)

theorem comparison_tail {xs ys : List V} {i j k l : Nat} (asyn : Bool)
    (same : xs.map Event.same ++ finalEvents asyn i j =
      ys.map Event.same ++ finalEvents asyn k l) :
    xs = ys ∧ i = k ∧ j = l := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | cons => cases asyn <;> cases same
    | nil =>
      cases asyn <;> cases same <;> exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => cases asyn <;> cases same
    | cons y ys =>
      change Event.same x :: _ = Event.same y :: _ at same
      obtain ⟨head,tail⟩ := List.cons.inj same
      cases head
      obtain ⟨rfl,p⟩ := ih tail
      exact ⟨rfl,p⟩

theorem equal_observations {p : Program} :
    run p.form = some (required p) ↔
      p.expected = observations p.form.nested (num 1) (num 10) (num 20) ∧
      p.callCount = 1 ∧ p.count = 6 := by
  rw [run,exact_trace,required,Option.some.injEq]
  constructor
  · intro eq
    rw [List.append_assoc,List.append_assoc] at eq
    exact comparison_tail p.form.asynchronous (List.append_cancel_left eq.symm)
  · intro eq
    rw [eq.1,eq.2.1,eq.2.2]

theorem check_iff {asyn : Bool} {p : Program} :
    check asyn p = true ↔
      p.form.asynchronous = asyn ∧ run p.form = some (required p) := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]

theorem check_count {asyn : Bool} {p : Program} (ok : check asyn p = true) :
    p.expected.length = (if p.form.nested then 6 else 4) := by
  have eq := (equal_observations.mp (check_iff.mp ok).2).1
  rw [eq]
  cases p.form.nested <;> rfl

end JsProof.Test262.AsyncWithMask
