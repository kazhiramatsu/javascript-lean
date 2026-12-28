import Test262LexicalInitAttempt
import Test262JumpBlockBinding

/-!
A direct failing declaration leaves the archived cell uninitialized. A captured callback fails, returns control to the harness, then the surrounding declaration initializes that same cell. The caller-visible Script completion is undefined in either case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open ForOf.Lexical (Atom)
open JumpBlock (instantiate extra)
open GeneratorMeta (unpack repack)

def visible (p : Program) (strict annex : Bool) : Bool :=
  p.captures && match p.whereAt with
    | .script => true
    | .block => extra strict annex
    | .procedure => false

/-- The first block-level function declaration is evaluated before
assert.throws. The optional variable receives this closure at that point. -/
def publish (p : Program) (strict annex : Bool) : Option Bool := do
  if !p.captures then pure false
  else match p.whereAt with
    | .script => pure true
    | .procedure => pure false
    | .block =>
      let b ← (instantiate .script (extra strict annex)).enter.evaluate
      pure b.legacy.value.isSome

theorem publication (p : Program) (strict annex) :
    publish p strict annex = some (visible p strict annex) := by
  unfold publish visible
  cases p.captures <;> cases p.whereAt <;> cases extra strict annex <;> rfl

structure Report where
  error : Fault
  atCatch : Store
  finalStore : Store
  globalFunction : Bool
  globalLexical : Bool
  deriving DecidableEq

def run (p : Program) (strict annex : Bool) (i : Site) (parent : Chain)
    (s : Store) : Option Report := do
  let publicName ← publish p strict annex
  let (fault,t) ← throws .reference (attempt p strict i parent s)
  let finalStore ← if p.captures then install i (initialValue p.fixed) t else some t
  pure ⟨fault,t,finalStore,publicName,p.captures && decide (p.whereAt = .script)⟩

def target (p : Program) (strict annex : Bool) (i : Site) (s : Store) : Report :=
  let t := reserve i p.fixed s
  let endState := if p.captures then initialized i p.fixed (initialValue p.fixed) t else t
  ⟨.temporal i,t,endState,visible p strict annex,p.captures && decide (p.whereAt = .script)⟩

theorem run_exact (p : Program) (strict annex : Bool) (i : Site) (parent : Chain)
    (s : Store) :
    run p strict annex i parent s = some (target p strict annex i s) := by
  have exposed := publication p strict annex
  have caught : throws .reference (attempt p strict i parent s) =
      some (.temporal i,reserve i p.fixed s) :=
    throws_iff.mpr ⟨attempted p strict i parent s,rfl⟩
  refine repack exposed (repack caught ?_)
  dsimp only [target]
  cases p.captures with
  | false => rfl
  | true => exact repack (once i p.fixed (initialValue p.fixed) .undef s).1 rfl

theorem witness {p strict annex i parent s r} (h : run p strict annex i parent s = some r) :
    r.error = .temporal i ∧
    lookup i r.atCatch = some ⟨p.fixed,.tdz⟩ ∧
    r.globalFunction = visible p strict annex ∧
    (∀ j, i ≠ j → lookup j r.finalStore = lookup j s) := by
  rw [run_exact] at h
  cases h
  refine ⟨rfl,reserved ..,rfl,?_⟩
  intro j diff
  dsimp only [target]
  cases p.captures with
  | true => exact outer_unchanged diff _ _ _
  | false => exact other (Ne.symm diff) _ _

theorem recalled {p strict annex i parent s r}
    (h : run p strict annex i parent s = some r) {body} (calls : p.use = .closure body) :
    let f : Closure := ⟨env p i parent,strict,body⟩
    f.call r.atCatch = some (.error (.temporal i),r.atCatch) ∧
    f.call r.finalStore = some (afterwards i p.fixed r.finalStore body) := by
  have tdz := (witness h).2.1
  have ok : lookup i r.finalStore = some ⟨p.fixed,.initialized (initialValue p.fixed)⟩ := by
    rw [run_exact] at h
    cases h
    have cap : p.captures = true := by rw [Program.captures,calls]
    dsimp only [target]
    rw [ite_eq_left cap]
    exact own ..
  exact ⟨captured rfl tdz,after (env := env p i parent) rfl ok strict body⟩

end JsProof.Test262.LexicalInit
