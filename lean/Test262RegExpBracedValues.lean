import Test262RegExpBracedSite

/-! A repeated string is converted before being concatenated. The
explicit repeat operation has an independent size and index check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

open Strings.Build (Method copies)
open StringBraced (text arg)

inductive Piece where
  | literal (s : Text)
  | repeatText (start unit : Text) (amount : Nat)
  deriving Lean.ToExpr

def value : Piece → Option Text
  | .literal s => if Strings.allowed s then some s else none
  | .repeatText start unit n =>
    if Strings.allowed start && Strings.allowed unit && decide (n ≤ 64) &&
        decide (ArraySearch.truncate (.ofNat n) = ArraySearch.Offset.natural n) then
      let out := start ++ copies unit n
      if Strings.allowed out then some out else none
    else none

inductive ValueAt (h : World) : Piece → Text → Prop where
  | literal : Text.Representable s → ValueAt h (.literal s) s
  | repeatText : StringBuild.Listed .times →
      Method.times.run ArraySearch.limit StringCalls.ops h (text unit) [arg n] =
        some ⟨.value (copies unit n),h,
          [.text (text unit) (.normal unit),.number (arg n) (.normal (.ofNat n))]⟩ →
      Text.Representable start → Text.Representable (start ++ copies unit n) →
      ValueAt h (.repeatText start unit n) (start ++ copies unit n)

theorem read (h : World) (ok : value x = some s) : ValueAt h x s := by
  cases x with
  | literal t =>
    rw [value] at ok
    split at ok
    next small => cases ok;exact .literal (Strings.allowed_iff.mp small)
    next => cases ok
  | repeatText start unit n =>
    rw [value] at ok
    split at ok
    next good =>
      obtain ⟨base,number⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp base
      obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp valid
      dsimp only at ok
      split at ok
      next yes =>
        cases ok
        have repr := Strings.allowed_iff.mp yes
        have capacity : Strings.Build.Fits ArraySearch.limit (unit.length * n) := by
          have bound := repr.2
          rw [List.length_append,Strings.Build.copies_length] at bound
          have room := Nat.le_trans (Nat.le_add_left _ _) bound
          exact Nat.le_min.mpr ⟨room,room⟩
        exact .repeatText (StringBuild.specified _)
          (Strings.Build.times_iff.mpr
            ⟨rfl,unit,h,.ofNat n,n,Strings.MatchCreation.primitive second _ _,rfl,
              of_decide_eq_true number,capacity,rfl,rfl⟩)
          (Strings.allowed_iff.mp first) repr
      next => cases ok
    next => cases ok

end JsProof.Test262.RegExpBraced
