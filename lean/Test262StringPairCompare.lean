import Test262StringPairRealm

/-!
ECMA-262 16th edition §§7.1.1, 7.2.13–14. Variable names and their reads are evaluated in source order before comparison. Loose equality on a string and a fresh String wrapper calls ToPrimitive with the default hint. A comparison of two typeof results already has two string operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPair
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (ObjectId Key)
open StringScripts (World getter)
open StringCreation (strictText typeName realm)

inductive Comparison where
  | strict (equal : Bool)
  | loose
  | differentStrings
  deriving Lean.ToExpr

def compareValues (h : World) (a b : V) : Comparison → Option World
  | .strict yes => if GeneratorMeta.strict a b = yes then some h else none
  | .loose => match a,b with
    | .primitive (.text s),.object i =>
      StringCreation.observe h (.object i) (.compareText false true s)
    | _,_ => none
  | .differentStrings => match a,b with
    | .primitive (.text x),.primitive (.text y) =>
      if x = y then none else some h
    | _,_ => none

def Converts (h : World) (i : ObjectId) (s : Text) (t : World) :=
  Objects.Conversion.Exotic.Converts realm.ops.conversion realm.ops.toPrimitive h none
    (.object i) (.normal (.primitive (.text s)),t)

inductive Compared (h : World) : V → V → Comparison → World → Prop where
  | strict : GeneratorMeta.strict a b = yes → Compared h a b (.strict yes) h
  | loose : Converts h i s t → Compared h (.primitive (.text s)) (.object i) .loose t
  | different : x ≠ y →
      Compared h (.primitive (.text x)) (.primitive (.text y)) .differentStrings h

theorem loose_iff : compareValues h (.primitive (.text s)) (.object i) .loose = some t ↔
    Converts h i s t := by
  constructor
  · intro hit
    obtain ⟨raw,converted,ok⟩ := StringCreation.loose_conversion
      (h := h) (v := .object i) (yes := true) (s := s) hit
    cases raw with
    | object | symbol => cases ok
    | primitive d =>
      rcases Harness.different d (.text s) ok with eq | ⟨_,bad⟩ | ⟨_,bad⟩
      · rw [eq] at converted; exact converted
      · cases bad
      · cases bad
  · intro step
    have yes : strictText s (.primitive (.text s)) = true :=
      (Harness.self (.text s)).mpr (by intro bad; cases bad)
    change StringCreation.observe h (.object i) (.compareText false true s) = _
    rw [StringCreation.observe,StringCreation.asPrimitive,
      Objects.Conversion.Exotic.run_iff.mpr step]
    change (do guard (strictText s (.primitive (.text s)) = true); pure t) = some t
    rw [yes]; rfl

theorem strict_distinct (h : World) (s : Text) (i : ObjectId) :
    compareValues h (.primitive (.text s)) (.object i) (.strict false) = some h := rfl

theorem compare_iff : compareValues h a b op = some t ↔ Compared h a b op t := by
  constructor
  · intro ok
    cases op with
    | strict yes =>
      dsimp only [compareValues] at ok
      split at ok
      next hit => cases ok; exact .strict hit
      next => cases ok
    | loose =>
      dsimp only [compareValues] at ok
      split at ok
      next s i => exact .loose (loose_iff.mp ok)
      next => cases ok
    | differentStrings =>
      dsimp only [compareValues] at ok
      split at ok
      next x y =>
        split at ok
        next => cases ok
        next diff => cases ok; exact .different diff
      next => cases ok
  · intro steps
    cases steps with
    | strict hit => rw [compareValues,ite_eq_left hit]
    | loose cv => exact loose_iff.mpr cv
    | different diff => rw [compareValues]; exact ite_eq_right diff

theorem loose_unique (c : Converts h i s t) (d : Converts h i s' t') :
    s = s' ∧ t = t' := by
  cases Objects.Conversion.Exotic.Converts.unique c d
  exact ⟨rfl,rfl⟩

/-- An ordinary wrapper's strict comparison cannot invoke conversion.
If loose equality holds, the same string must be returned from the
default-hint conversion. Its effects determine the next heap. -/
theorem two_comparisons (ok : Compared h (.primitive (.text s)) (.object i) .loose t) :
    Converts h i s t ∧
    Compared t (.primitive (.text s)) (.object i) (.strict false) t :=
  ⟨loose_iff.mp (compare_iff.mpr ok),compare_iff.mp (strict_distinct ..)⟩

end JsProof.Test262.StringPair
