import Test262JumpBlockGuard
import Test262JumpBlockProjection

/-!
Each successful Script has its own projected state and precise trace. Verify both availability and absence of web legacy semantics. Strict code always follows the lexical-only branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open GeneratorMeta (strict num)
open Values (Text)

structure Program where
  form : Form
  expected : Numbers
  message : List Text
  deriving Lean.ToExpr

/-- All nonempty assertion operands are read from the original expression.
For two-variable Scripts the fixed unused xx/yy projection is zero. -/
def Scenario (p : Program) (enabled : Bool) : Prop :=
  let s := projected enabled p.form
  Finished enabled p.form ∧
  s.data.fits = true ∧ s.data = p.expected ∧
  (∀ k, strict (num (s.data.read k)) (num (p.expected.read k)) = true) ∧
  conclude p.form.nested p.expected s = some (.normal (some .undef),s.inspect .x) ∧
  s.scope.lexical = none ∧ s.scope.home = p.form.home ∧ s.another = !s.returned

def verify (p : Program) (enabled : Bool) :=
  let s := projected enabled p.form
  complete enabled p.form && (s.data.fits && decide (s.data = p.expected))

theorem verify_iff {p enabled} : verify p enabled = true ↔ Scenario p enabled := by
  unfold verify Scenario
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true,complete_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨done,ok,eq⟩
    exact ⟨done,ok,eq,matched ok eq,final_value eq _,scoped_result _ _⟩
  · rintro ⟨done,ok,eq,_⟩
    exact ⟨done,ok,eq⟩

def Observed (p : Program) : Prop :=
  ∀ strict annex, Scenario p (extra strict annex)

def check (p : Program) := verify p false && verify p true

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,verify_iff,verify_iff]
  constructor
  · rintro ⟨ordinary,legacy⟩ strict annex
    cases extra strict annex with
    | false => exact ordinary
    | true => exact legacy
  · intro all
    exact ⟨all true false,all false true⟩

theorem from_result {p} (ok : check p = true) (strict annex : Bool) :
    let enabled := extra strict annex
    let s := projected enabled p.form
    execute enabled p.form = some (.normal (some .undef),s) ∧
    conclude p.form.nested p.expected s = some (.normal (some .undef),s.inspect .x) ∧
    s.data = p.expected := by
  obtain ⟨run,_,eq,_,endIf,_⟩ := check_iff.mp ok strict annex
  exact ⟨run,endIf,eq⟩

theorem global_skip {p : Program} {n dead} (ok : check p = true)
    (top : p.form = .global n dead) (strict annex : Bool) :
    ∃ t, execute (extra strict annex) p.form = some (.normal (some .undef),t) ∧
      t.data.y = 0 ∧ t.scope.reached = false ∧
      t.scope.global.own (GeneratorMeta.key "IN_DO_FUNC") =
      if extra strict annex then some (.data .undef true true false) else none := by
  have ran := (from_result ok strict annex).1
  rw [top] at ran ⊢
  refine ⟨_,ran,rfl,rfl,?_⟩
  rw [global_alias]
  cases extra strict annex <;> rfl

end JsProof.Test262.JumpBlock
