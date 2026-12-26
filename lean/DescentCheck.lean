import DescentQuadratic
import DescentSource

/-!
The precondition in these certificates is the exact domain of termination
of the parsed scheme. The domain is always displayed explicitly in the
proof. A parse error is distinct from a well-formed non-additive scheme.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent.Source

def checkQuadratic (text : String) (q : Quadratic) : JsProof.Result Quadratic.Decision :=
  match parseOne text with
  | .error diagnostic => .error diagnostic
  | .ok d => .ok (q.check d.scheme)

namespace Corresponds

variable {text : String} {d : Declaration} {q : Quadratic}

theorem check_eq (parsed : Corresponds text d) (q : Quadratic) :
    checkQuadratic text q = .ok (q.check d.scheme) := by
  unfold Corresponds at parsed
  rw [checkQuadratic, parsed]

theorem proved_iff (parsed : Corresponds text d) (q : Quadratic) :
    checkQuadratic text q = .ok .proved ↔
    d.scheme.op = .add ∧ Satisfies text d.scheme.Reaches q.post := by
  rw [parsed.check_eq, Except.ok.injEq, q.proved_iff, parsed.satisfies_iff]

theorem refuted_iff (parsed : Corresponds text d) (q : Quadratic) :
    (∃ w, checkQuadratic text q = .ok (.refuted w)) ↔
    d.scheme.op = .add ∧ ¬ Satisfies text d.scheme.Reaches q.post := by
  rw [parsed.satisfies_iff, ← q.refuted_iff]
  constructor
  · rintro ⟨w, h⟩
    rw [parsed.check_eq] at h
    exact ⟨w, Except.ok.inj h⟩
  · rintro ⟨w, h⟩
    exact ⟨w, by rw [parsed.check_eq, h]⟩

theorem exposes {w : Quadratic.Witness} (parsed : Corresponds text d)
    (bad : checkQuadratic text q = .ok (.refuted w)) :
    q.Minimal d.scheme w ∧ Executes text w.input w.actual w.steps ∧
    ¬ Satisfies text d.scheme.Reaches q.post := by
  rw [parsed.check_eq] at bad
  have failure := Quadratic.exposes (Except.ok.inj bad)
  exact ⟨failure, parsed.refuted failure.counterexample⟩

theorem inferred (parsed : Corresponds text d) (op : d.scheme.op = .add) :
    Satisfies text d.scheme.Reaches (Quadratic.inferred d.scheme).post :=
  (parsed.satisfies_iff _ _).mpr (Quadratic.inferred_correct op)

end Corresponds

end JsProof.Descent.Source
