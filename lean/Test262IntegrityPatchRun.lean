import Test262IntegrityPatchLiteral

set_option backward.match.sparseCases false
namespace JsProof.Test262.IntegrityPatch
open Objects
open Objects.Properties (Field)
open Values (Datum)

inductive Site where
  | accessor | data
  deriving Lean.ToExpr, Repr

def Site.name (s : Subject) : Site → Key
  | .accessor => s.key
  | .data => symbol

def Site.id : Site → ObjectId
  | .accessor => firstId
  | .data => secondId

structure Assertion where
  site : Site
  field : Field
  expected : Datum
  deriving Lean.ToExpr, Repr

structure Program where
  source : Subject
  assertions : List Assertion
  deriving Lean.ToExpr, Repr

def test (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  decide (Objects.get inert h i k (.object i) 2 = some (.normal v,h))

def checks (s : Subject) (h : World) (a : Assertion) :=
  test h saved (a.site.name s) (.object a.site.id) &&
  test h a.site.id a.field.key (.primitive a.expected)

def Holds (s : Subject) (h : World) (a : Assertion) :=
  Get inert h saved (a.site.name s) (.object saved) 2 (.normal (.object a.site.id),h) ∧
  Get inert h a.site.id a.field.key (.object a.site.id) 2 (.normal (.primitive a.expected),h)

theorem test_iff {h i k v} : test h i k v = true ↔
    Get inert h i k (.object i) 2 (.normal v,h) :=
  decide_eq_true_iff.trans get_iff.symm

theorem checks_iff {s h a} : checks s h a = true ↔ Holds s h a :=
  Bool.and_eq_true_iff.trans (and_congr test_iff test_iff)

def check (p : Program) : Bool :=
  match execute p.source with
  | some o => p.assertions.all (checks p.source (final p.source o))
  | none => false

def Verified (p : Program) :=
  ∃ o, Run p.source o ∧ ∀ a ∈ p.assertions, Holds p.source (final p.source o) a

theorem observed {s h} {xs : List Assertion} (ok : xs.all (checks s h) = true) :
    ∀ a ∈ xs, Holds s h a := by
  induction xs with
  | nil => intro a mem;cases mem
  | cons x xs ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    intro a mem
    cases mem with
    | head => exact checks_iff.mp first
    | tail _ rest => exact ih more a rest

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next o run => exact ⟨o,executed run,observed ok⟩
  next => cases ok

end JsProof.Test262.IntegrityPatch
