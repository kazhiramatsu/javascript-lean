import Test262LexicalShadowRestore
import Test262IfChoiceRule

/-!
A block exits with its outer name visible again. A later conditional reuses that name in a fresh sibling block. Both declarations execute for a true discriminant, and the assertion helper's successful call returns undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalShadow
open ClassicForCells (Cell)
open ForOf.Lexical (Atom Answer)
open TryFlow (Conditional Action)

/-- The first block binds one or two distinct names. The second block
in the true branch reintroduces only the main name. -/
structure Blocks where
  fixed : Bool
  main : Lane
  second : Atom
  checks : Two
  extra : Option (Lane × Atom)
  deriving Lean.ToExpr

def Blocks.old (b : Blocks) := b.main.enter b.fixed
def Blocks.newCell (b : Blocks) := reenter b.old b.fixed b.second

def positive : TryFlow.Test Cell Atom := fun s => some (.ok (.primitive (.flag true)),s)

def branch (b : Blocks) : Action Cell Atom := fun old => do
  let fresh := reenter old b.fixed b.second
  let result := if accepted (read fresh) b.checks.second then
    TryFlow.Result.normal (some (.undef : Atom)) else .thrown (.object 0)
  pure (result,fresh)

def checkExtra (fixed : Bool) : Option (Lane × Atom) → Bool
  | none => true
  | some (l,wanted) => accepted (l.enter fixed).leave wanted

def checkBlocks (b : Blocks) :=
  checkExtra b.fixed b.extra && accepted b.old.leave b.checks.first &&
    accepted (read b.newCell) b.checks.second

theorem extra_iff {fixed e} : checkExtra fixed e = true ↔
    ∀ l v, e = some (l,v) → (l.enter fixed).leave = some (.normal v) := by
  cases e with
  | none => exact ⟨fun _ _ _ => nofun,fun _ => rfl⟩
  | some pair =>
    obtain ⟨l,v⟩ := pair
    rw [checkExtra,accepted_iff]
    exact ⟨fun h a b eq => (by cases eq;exact h),fun h => h l v rfl⟩

theorem branch_taken {b} (ok : accepted (read b.newCell) b.checks.second = true) :
    Conditional .undef Objects.Properties.truthy positive (branch b) TryFlow.empty b.old
      (.normal (some .undef),b.newCell) := by
  refine .left (result := (.normal (some (Objects.Value.undef)),b.newCell)) rfl rfl ?_
  change some ((if accepted (read b.newCell) b.checks.second then
    TryFlow.Result.normal (some (.undef : Atom)) else .thrown (.object 0)),b.newCell) = _
  rw [ite_eq_left ok]

structure BlocksDone (b : Blocks) : Prop where
  extra : ∀ l v, b.extra = some (l,v) → (l.enter b.fixed).leave = some (.normal v)
  before : b.old.leave = some (.normal b.checks.first)
  fresh : b.newCell.address ≠ b.old.address
  inside : read b.newCell = some (.normal b.checks.second)
  executed : Conditional .undef Objects.Properties.truthy positive (branch b) TryFlow.empty b.old
    (.normal (some .undef),b.newCell)
  restoredOuter : b.newCell.leave = some (.normal b.main.outer)
  archived : b.old.capture.invoke b.newCell.memory = some (.normal b.main.inner)

theorem checkBlocks_iff {b} : checkBlocks b = true ↔ BlocksDone b := by
  rw [checkBlocks,Bool.and_eq_true,Bool.and_eq_true,extra_iff,accepted_iff]
  constructor
  · rintro ⟨⟨extras,before⟩,ok⟩
    exact ⟨extras,before,(replaced b.old b.fixed b.second).1,accepted_iff.mp ok,
      branch_taken ok,restored ..,retained ..⟩
  · intro h
    exact ⟨⟨h.extra,h.before⟩,accepted_iff.mpr h.inside⟩

inductive Program where
  | loop (p : Plan)
  | blocks (b : Blocks)
  deriving Lean.ToExpr

def check : Program → Bool
  | .loop p => checkLoop p
  | .blocks b => checkBlocks b

def Observed : Program → Prop
  | .loop p => Finished p
  | .blocks b => BlocksDone b

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | loop => exact checkLoop_iff
  | blocks => exact checkBlocks_iff

end JsProof.Test262.LexicalShadow
