import ObjectIntlRoundRaw

/-!
FormatNumericToString §16.5.3. When both rounding modes are active
a strict comparison is required. A tie chooses significant digits for
morePrecision and fraction digits for lessPrecision.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Digits (Parts Limits Priority)

def combine (more : Bool) (f s : Raw) : Raw := if f.finer s = more then f else s

def run (mode : Mode) (x : Decimal) : Parts → Option Raw
  | ⟨some f,none,step,.auto⟩ =>
    if 0 < step then some (fixedAt mode x f step) else none
  | ⟨none,some s,1,.auto⟩ => precisionAt mode x s
  | ⟨some f,some s,1,.more⟩ => (precisionAt mode x s).map (combine true (fixedAt mode x f 1))
  | ⟨some f,some s,1,.less⟩ => (precisionAt mode x s).map (combine false (fixedAt mode x f 1))
  | _ => none

inductive Rounded (mode : Mode) (x : Decimal) : Parts → Raw → Prop where
  | fraction {f step r} (fixed : Fixed mode x f step r) :
      Rounded mode x ⟨some f,none,step,.auto⟩ r
  | significant {s r} (precision : Precision mode x s r) :
      Rounded mode x ⟨none,some s,1,.auto⟩ r
  | more {f s a b} (fixed : Fixed mode x f 1 a) (precision : Precision mode x s b) :
      Rounded mode x ⟨some f,some s,1,.more⟩ (combine true a b)
  | less {f s a b} (fixed : Fixed mode x f 1 a) (precision : Precision mode x s b) :
      Rounded mode x ⟨some f,some s,1,.less⟩ (combine false a b)

theorem rounded {mode x p r} (ok : run mode x p = some r) : Rounded mode x p r := by
  unfold run at ok
  split at ok
  next f step =>
    split at ok
    next positive => cases ok; exact .fraction (fixedDone _ _ _ positive)
    next => contradiction
  next => exact .significant (precisionDone ok)
  next f s =>
    cases done : precisionAt mode x s with
    | none => rw [done] at ok; contradiction
    | some b =>
      rw [done] at ok
      cases ok
      exact .more (fixedDone _ _ _ (Nat.succ_pos 0)) (precisionDone done)
  next f s =>
    cases done : precisionAt mode x s with
    | none => rw [done] at ok; contradiction
    | some b =>
      rw [done] at ok
      cases ok
      exact .less (fixedDone _ _ _ (Nat.succ_pos 0)) (precisionDone done)
  next => contradiction

end JsProof.Objects.Intl.Round
