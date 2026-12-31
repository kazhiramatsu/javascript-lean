import ObjectIntlCivilEraPrefix

/-!
Require completion of all groups under distinct localizations.
The first two loops additionally carry both supported native traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Temporal.Civil (System)
open Values (Text)
open Options (ascii)
open NumberSpan (Item textValue render)
open TemporalWall (heap part)
open LunarFields (find owns)

structure Program where
  many : List Group
  ethio : List Year
  single : List Group
  empty : List System
  deriving Repr, Lean.ToExpr

def via (xs : List Year) : Group := ⟨.fixed .ethiopic,xs⟩

def sized (p : Program) :=
  p.many.length = 6 ∧ p.single.length = 6 ∧ p.empty.length = 2 ∧ p.ethio.length = 3

def validSize (p : Program) := decide (p.many.length = 6 ∧ p.single.length = 6 ∧
  p.empty.length = 2 ∧ p.ethio.length = 3)

def verify (p : Program) :=
  validSize p && firstPair p.many &&
  p.many.all (check .unique) && check .bridge (via p.ethio) &&
  p.single.all (check .constant) && p.empty.all fun s => decide (code s .y2025 = none)

structure Passed (p : Program) : Prop where
  groups : sized p
  different : FirstDifference p.many
  unique : ∀ g ∈ p.many, Holds .unique g
  ethio : Holds .bridge (via p.ethio)
  constant : ∀ g ∈ p.single, Holds .constant g
  empty : ∀ s ∈ p.empty, Unlabelled s .y2025

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,validSize,decide_eq_true_eq,Values.checked_all,Values.checked_all,
      Values.checked_all] at ok
  obtain ⟨⟨⟨⟨⟨len,first⟩,a⟩,b⟩,c⟩,d⟩ := ok
  exact ⟨len,difference first,fun g h => holds (a g h),holds b,fun g h => holds (c g h),
    fun s h => absent (of_decide_eq_true (d s h))⟩

end JsProof.Objects.Intl.CivilEra
