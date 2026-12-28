import Test262LexicalForConsumer
import Test262LexicalForFormula

/-!
One source program executes both loops. The first carries its lexical bindings and full array history into a consumer with an independent counter. Script completion comes from the second loop and is undefined in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open ClassicFor (Execution)

def check (p : Program) := valid p && visits p p.n

def Stored (p : Phase) (n offset : Nat) :=
  let s := series p n offset
  s.saved.length = size p n ∧ answers s = forecast p offset n 0 ∧
    ∀ k, k < size p n → ∃ f, pick s.saved k = some f ∧ f.id = siteAt p k ∧
      f.fn.invoke s.current.cell.memory = some (.normal (ForOf.Lexical.num (valueAt p offset k)))

theorem stored (p n offset) : Stored p n offset :=
  ⟨length p n offset,history p n offset,fun _ h => function_at h⟩

structure Observed (p : Program) : Prop where
  exact : valid p = true
  producer : ∃ last, Execution (loop p.phase p.n) [] (p.n+1) (start p.other)
    ⟨.test,.normal (some last),final p.phase p.n p.other⟩
  first : Stored p.phase p.n 0
  second : ∀ offset e, p.second = some (offset,e) → Stored p.phase p.n offset
  checked : ∀ i, i < p.n → Checked p i
  client : Execution (consumer p) [] (p.n+1) (origin 0) (finished p.n)

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨bounds,all⟩
    exact ⟨bounds,execution p.phase p.n p.other,stored _ _ _,fun _ _ _ => stored _ _ _,
      fun i lt => (pass_iff bounds).mp (all_before.mp all i lt),visits_iff.mp all⟩
  · intro obs
    exact ⟨obs.exact,visits_iff.mpr obs.client⟩

theorem refuted {p} (bounds : valid p = true) (bad : check p = false) :
    ∃ i, i < p.n ∧ (∀ k, k < i → Checked p k) ∧ ¬ Checked p i ∧
      Execution (consumer p) [] (i+1) (origin 0) (failure i) := by
  rw [check,bounds,Bool.true_and] at bad
  obtain ⟨i,inside,front,wrong⟩ := first_error bad
  refine ⟨i,inside,fun k lt => (pass_iff bounds).mp (all_before.mp front k lt),?_,
    interrupted front inside wrong⟩
  intro h
  have impossible := (pass_iff bounds).mpr h
  rw [wrong] at impossible
  cases impossible

end JsProof.Test262.LexicalFor
