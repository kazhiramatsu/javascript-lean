import Test262RegExpIdentityAlias

/-! Copy construction reissues the same pattern and flags and
returns a distinct object. All compared properties are read with the
left receiver first and the right receiver second. The claim about
source holds for every deterministic escape spelling. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIdentity
open Objects
open RegExpDisplay (Original Slots)
open RegExpModifier (Source)
open RegExpCopy (copied Cloned cloned)
open RegExpUndefined (Form initial)
open RegExpObservation (Field EqualAll equal compared realized)

def original (s : Source) : Original := ⟨s.x.pattern,s.x.code⟩

def mirrorCheck (s : Source) (f : Form) (fields : List Field) :=
  match copied (initial f) ⟨s,none⟩ with
  | some a => RegExpUndefined.check a.intermediate.heap f &&
      fields.all (equal a.final a.i a.j (original s))
  | none => false

def Mirrored (s : Source) (f : Form) (fields : List Field) :=
  ∃ a, Cloned (initial f) ⟨s,none⟩ a ∧
    RegExpUndefined.Evaluated a.intermediate.heap f .undef ∧
    (∃ slots : Slots, slots a.i = some (original s) ∧ slots a.j = some (original s) ∧
      ∀ k, k ≠ a.i → k ≠ a.j → slots k = none) ∧
    EqualAll a.final a.i a.j (original s) fields

theorem mirrored (ok : mirrorCheck s f fields = true) : Mirrored s f fields := by
  unfold mirrorCheck at ok
  split at ok
  next a hit =>
    obtain ⟨arg,values⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨a,cloned hit,RegExpUndefined.evaluated arg,realized _ _ _,compared values⟩
  next => cases ok

inductive Goal where
  | aliasing (probe : Probe)
  | copy (fields : List Field)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  source : Source
  flags : Form
  goal : Goal
  deriving Repr, DecidableEq, Lean.ToExpr

def check (p : Program) :=
  match p.goal with
  | .aliasing q => aliasCheck p.source p.flags q
  | .copy fs => mirrorCheck p.source p.flags fs

def Verified (p : Program) :=
  match p.goal with
  | .aliasing q => Aliased p.source p.flags q
  | .copy fs => Mirrored p.source p.flags fs

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨s,f,g⟩ := p
  cases g with
  | aliasing => exact aliased ok
  | copy => exact mirrored ok

end JsProof.Test262.RegExpIdentity
