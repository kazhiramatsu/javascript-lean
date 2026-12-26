import TestNegative

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative

theorem Chain.unique {ts left right} (a : Chain ts left) (b : Chain ts right) :
    left = right := by
  induction a generalizing right with
  | atom | grouped => cases b; rfl
  | next _ ih =>
    cases b with
    | next rest => exact congrArg (List.cons _) (ih rest)
  | groupedNext _ ih =>
    cases b with
    | groupedNext rest => exact congrArg (List.cons _) (ih rest)

theorem Spelling.unique {ts left right} (a : Spelling ts left) (b : Spelling ts right) :
    left = right := by
  cases a with
  | chain sub =>
    cases b with
    | chain other => exact congrArg Shape.chain (sub.unique other)
    | _ => cases sub
  | _ =>
    cases b <;> first | rfl | rename_i chain; cases chain

theorem Isolated.unique {strict text left right}
    (a : Isolated strict text left) (b : Isolated strict text right) : left = right := by
  obtain ⟨_, ts, body, lex, iso, view⟩ := a
  obtain ⟨_, ts', body', lex', iso', view'⟩ := b
  cases lex.deterministic lex'
  rw [iso] at iso'
  cases iso'
  exact view.unique view'

/-- An admitted control excludes this local error witness. It makes no claim
    about JavaScript outside these grammar projections. -/
theorem control {strict text shape} (seen : inspect strict text = some shape)
    (ok : Permitted strict shape) : ¬ SyntaxError strict text := by
  have recognized := inspect_sound seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

end JsProof.Test262.Negative
