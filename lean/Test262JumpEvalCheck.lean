import Test262JumpEvalFlow

/-!
The direct transfer must be valid in the outer labelled loop, invalid as the eval Script, and followed by the successful handler. Caught harness errors are counted permanently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpEval
open GeneratorMeta (V)
abbrev Program := Values.Text

def clean (s : State) : Bool :=
  decide (s.x = 1) && (decide (s.y = 0) && decide (s.failed = 0))

def check (code : Program) :=
  (decode code).isSome &&
    match evaluate code {} with
    | some (.normal (some (.primitive .undef)),t) => clean t
    | _ => false

def Observed (code : Program) : Prop :=
  ∃ j, decode code = some j ∧ Parsed code j ∧ j.name = "LABEL1" ∧
    invalid j enclosing = false ∧ invalid j (enterEval enclosing) = true ∧
    TryFlow.Execution .undef (block code) (some handler) none {}
      (.normal (some .undef),post {} code) ∧
    (post {} code).x = 1 ∧ (post {} code).y = 0 ∧
    (post {} code).failed = 0 ∧ (post {} code).attempts = [code] ∧
    (post {} code).caught = [exception {}] ∧
    realm.heap.node (allocateError realm).1 = none ∧
    (post {} code).world.instanceTest (exception {}) 0 = some true ∧
    GeneratorMeta.Chain (post {} code).world.heap 1 (allocateError realm).1 12 true

theorem complete {p j} (read : decode p = some j) : Observed p :=
  ⟨j,read,decoded read,(exact_target read).1,(exact_target read).2,isolated _ _,execution read,
    rfl,rfl,rfl,rfl,rfl,(fresh realm).1,syntaxInstance.1,syntaxInstance.2.2.2⟩

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro hit
    rw [check,Bool.and_eq_true] at hit
    cases eq : decode p with
    | none => rw [eq] at hit;cases hit.1
    | some j => exact complete eq
  · rintro ⟨j,read,_,_,_,_,run,_⟩
    rw [check,read,evaluate,TryFlow.run_iff.mpr run]
    rfl

theorem execution_unique {p} (ok : Observed p) {out}
    (ran : evaluate p {} = some out) : out = (.normal (some .undef),post {} p) := by
  obtain ⟨_,_,_,_,_,_,spec,_⟩ := ok
  exact (TryFlow.run_iff.mp ran).deterministic spec

end JsProof.Test262.JumpEval
