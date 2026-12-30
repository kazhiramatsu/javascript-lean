import ObjectIntlCaseContext

/-!
All language-specific lower and upper case conditions from the
Unicode 17.0.0 SpecialCasing file for Lithuanian, Turkish and Azeri.
The fallback goes through the ordinary contextual mapping, including
final sigma. The read-only context is always the original input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Strings.SpecialCase
open Casing (Direction Points point Bounded bounded_all)
open Values (Text)

inductive Language where
  | undetermined | azeri | turkish | lithuanian
  deriving Repr, Lean.ToExpr, DecidableEq

def Language.name : Language → String
  | .undetermined => "und" | .azeri => "az" | .turkish => "tr" | .lithuanian => "lt"

def turkic (d : Direction) (before : Points) (x : Nat) (after : Points) : Option Points :=
  match d with
  | .lower =>
    if x = 0x130 then some [0x69]
    else if x = 0x307 ∧ afterI before then some []
    else if x = 0x49 ∧ ¬ beforeDot after then some [0x131]
    else none
  | .upper => if x = 0x69 then some [0x130] else none

def baltic (d : Direction) (before : Points) (x : Nat) (after : Points) : Option Points :=
  match d with
  | .upper => if x = 0x307 ∧ afterSoft before then some [] else none
  | .lower =>
    if x = 0xcc then some [0x69,0x307,0x300]
    else if x = 0xcd then some [0x69,0x307,0x301]
    else if x = 0x128 then some [0x69,0x307,0x303]
    else if moreAbove after then
      if x = 0x49 then some [0x69,0x307]
      else if x = 0x4a then some [0x6a,0x307]
      else if x = 0x12e then some [0x12f,0x307]
      else none
    else none

def override (lang : Language) (d : Direction) (before : Points) (c : Nat) (after : Points) :=
  match lang with
  | .azeri | .turkish => turkic d before c after
  | .lithuanian => baltic d before c after
  | .undetermined => none

def convert (lang : Language) (d : Direction) (before : Points) (c : Nat) (after : Points) :=
  (override lang d before c after).getD (point d before c after)

inductive Applied (lang : Language) (d : Direction) (before : Points) (c : Nat) (after : Points) :
    Points → Prop where
  | tailored : override lang d before c after = some span → Applied lang d before c after span
  | ordinary : override lang d before c after = none → Casing.Point d before c after span →
      Applied lang d before c after span

variable {lang : Language} {d : Direction} {before after span : Points} {c : Nat}

theorem applied_iff :
    convert lang d before c after = span ↔ Applied lang d before c after span := by
  constructor
  · intro eq;cases eq
    unfold convert
    cases rule : override lang d before c after with
    | none => exact .ordinary rule (Casing.point_iff.mp rfl)
    | some xs => exact .tailored rule
  · intro rule
    cases rule with
    | tailored yes => rw [convert,yes];rfl
    | ordinary no fallback =>
      rw [convert,no]
      exact Casing.point_iff.mpr fallback

private theorem turkic_bounded (yes : turkic d before c after = some span) : Bounded span := by
  unfold turkic at yes
  split at yes <;> repeat' first | split at yes | cases yes | exact bounded_all rfl

private theorem baltic_bounded (yes : baltic d before c after = some span) : Bounded span := by
  unfold baltic at yes
  split at yes <;> repeat' first | split at yes | cases yes | exact bounded_all rfl

theorem convert_bounded (small : c < 0x110000) :
    Bounded (convert lang d before c after) := by
  unfold convert
  cases rule : override lang d before c after with
  | none => exact Casing.point_bounded small
  | some xs =>
    cases lang with
    | undetermined => cases rule
    | turkish | azeri => exact turkic_bounded rule
    | lithuanian => exact baltic_bounded rule

theorem dot_removed (xs : Points) (h : Reaches soft before) :
    convert .lithuanian .upper before 0x307 xs = [] := by
  change (baltic .upper before 0x307 xs).getD (point .upper before 0x307 xs) = []
  rw [baltic,ite_eq_left ⟨rfl,afterSoft_iff.mpr h⟩];rfl

theorem turkish_afterI (xs : Points) (h : afterI before = true) :
    convert .turkish .lower before 0x307 xs = [] := by
  change (turkic .lower before 0x307 xs).getD (point .lower before 0x307 xs) = []
  rw [turkic,ite_eq_right (by decide),ite_eq_left ⟨rfl,h⟩];rfl

end JsProof.Objects.Strings.SpecialCase
