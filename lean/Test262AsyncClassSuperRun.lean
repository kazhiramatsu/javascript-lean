import Test262AsyncClassSuperQueue

/-!
Exactly two FIFO jobs suffice and are necessary even when the comparison fails. The rejection handler receives the assertion error as its argument, so a mere call to $DONE is insufficient.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Values (Text)

theorem on_parent (p : Phase) (x y : Text) :
    (driver p x y).engine.handle (AsyncEdge.pop (start p x)) (.compare,fulfilled x) =
      some (compared p x y) := by
  change AsyncEdge.send _ (some (_, [AsyncEdge.Op.settle 0 (next p x y)])) = _
  unfold compared
  cases test : (string x).same (string y) <;>
    simp only [next,check,test] <;> rfl

theorem on_child (p : Phase) (x y : Text) :
    (driver p x y).engine.handle (AsyncEdge.pop (compared p x y)) (.report,next p x y) =
      some (finished p x y) := rfl

theorem runs (p : Phase) (x y : Text) :
    Reactions.Runs (driver p x y).engine (start p x) (history p x y) (finished p x y) :=
  .next rfl (on_parent p x y) (.next rfl (on_child p x y) (.idle rfl))

theorem completed (p : Phase) (x y : Text) :
    (finished p x y).tasks.lookup 0 = some (.settled (next p x y)) ∧
    (finished p x y).tasks.lookup 1 = some (.settled (fulfilled x)) ∧
    (finished p x y).tasks.lookup 2 = some (.settled success) ∧
    (finished p x y).tasks.queue = [] ∧
    (finished p x y).tasks.unhandled = [] ∧
    (finished p x y).data.assertions = [(string x,string y)] ∧
    (finished p x y).data.reports = [[payload (next p x y)]] :=
  by
    refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
    unfold finished compared
    cases e : next p x y <;> rfl

theorem ready (p : Phase) (x : Text) :
    AsyncEdge.Execution (driver p x x) (start p x) (history p x x) (finished p x x) := by
  refine ⟨launched p x x,runs p x x,?_,(completed p x x).2.2.2.2.1⟩
  change (decide ([[payload (next p x x)]] = [[undef]]) && (string x).same (string x)) = true
  rw [correct,(checked _ _).mpr rfl]
  rfl

theorem differs (p : Phase) {x y : Text} (ne : x ≠ y) :
    (finished p x y).tasks.lookup 0 = some (.settled failure) ∧
    (finished p x y).data.reports = [[.testError 0]] ∧
    ¬(driver p x y).valid (finished p x y) := by
  have h := wrong p ne
  refine ⟨?_,?_,?_⟩
  · exact (completed p x y).1.trans (by rw [h])
  · change [[payload (next p x y)]] = _
    rw [h];rfl
  · intro ok
    have yes := (Bool.and_eq_true _ _).mp ok.1
    exact ne ((checked x y).mp yes.2)

theorem passes_iff {p : Phase} {x y : Text} :
    (driver p x y).Passes ↔ x = y := by
  constructor
  · rintro ⟨s,jobs,t,e⟩
    cases Option.some.inj ((launched p x y).symm.trans e.start)
    cases ((runs p x y).deterministic e.steps).2
    by_cases eq : x = y
    · exact eq
    · exact False.elim ((differs p eq).2.2 e.accepted)
  · rintro rfl
    exact ⟨_,_,_,ready p x⟩

theorem exact_budget (p : Phase) (x y : Text) (n : Nat) :
    (∃ out, (driver p x y).run n = some out) ↔ 2 ≤ n := by
  unfold AsyncEdge.Driver.run
  rw [launched]
  exact (runs p x y).budget n

theorem post (p : Phase) (x : Text) :
    (finished p x x).tasks.lookup 0 = some (.settled success) ∧
    (finished p x x).data.reports = [[undef]] ∧
    (finished .body x x).data.localX = string x ∧
    (finished .parameter x x).data.localX = operand := by
  refine ⟨(completed p x x).1.trans (by rw [correct]),?_,rfl,rfl⟩
  change [[payload (next p x x)]] = _
  rw [correct];rfl

end JsProof.Test262.AsyncClassSuper
