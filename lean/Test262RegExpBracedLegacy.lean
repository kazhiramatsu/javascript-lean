import Test262RegExpRawUnitsProgram

/-! In the Annex B, non-Unicode grammar, \\u before a left brace
denotes the identity escape 'u'. Only a nonempty all-decimal body can
become an exact quantifier. A hexadecimal body with a letter instead
spells literal braces and characters in this restricted language. -/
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

def one (cp : Nat) : Pattern := .one ⟨[.atom (.literal cp)],false⟩

def sequence : Text → Pattern
  | [] => .empty
  | u :: xs => RegExpSyntax.join (one u) (sequence xs)

def decimal (v : Nat) : Text → Option Nat
  | [] => some v
  | u :: xs => if 48 ≤ u ∧ u ≤ 57 then decimal (v*10 + (u-48)) xs else none

inductive Decimal : Nat → Text → Nat → Prop where
  | stop : Decimal v [] v
  | digit : 48 ≤ u → u ≤ 57 → Decimal (v*10 + (u-48)) xs n → Decimal v (u :: xs) n

theorem decimal_iff : decimal v xs = some n ↔ Decimal v xs n := by
  constructor
  · induction xs generalizing v with
    | nil => intro eq;cases eq;exact .stop
    | cons x xs ih =>
      intro eq
      rw [decimal] at eq
      split at eq
      next d => exact .digit d.1 d.2 (ih eq)
      next => cases eq
  · intro h
    induction h with
    | stop => rfl
    | digit lo hi _ ih => rw [decimal,ite_eq_left ⟨lo,hi⟩,ih]

def legacy (s : Text) : Option Pattern := do
  let 92 :: 117 :: 123 :: body := s | none
  let 125 :: rev := body.reverse | none
  let ds := rev.reverse
  if !ds.isEmpty && ds.all (fun u => (RegExpIdentifier.digit u).isSome) then
    match decimal 0 ds with
    | some n => if n ≤ 64 then some (.times n (some n) true (one 117)) else none
    | none => some (sequence (117 :: 123 :: (ds ++ [125])))
  else none

inductive Suffix (ds : Text) : Pattern → Prop where
  | quantifier : Decimal 0 ds n → n ≤ 64 → Suffix ds (.times n (some n) true (one 117))
  | text : (∀ n, ¬Decimal 0 ds n) → Suffix ds (sequence (117 :: 123 :: (ds ++ [125])))

def Legacy (s : Text) (p : Pattern) :=
  ∃ ds, s = 92 :: 117 :: 123 :: (ds ++ [125]) ∧ ds.isEmpty = false ∧
    ds.all (fun u => (RegExpIdentifier.digit u).isSome) = true ∧ Suffix ds p

theorem reversed {body rev : Text} (eq : body.reverse = 125 :: rev) :
    body = rev.reverse ++ [125] := by
  have h := congrArg List.reverse eq
  rw [List.reverse_reverse,List.reverse_cons] at h
  exact h

theorem parsed_legacy (ok : legacy s = some p) : Legacy s p := by
  unfold legacy at ok
  split at ok
  next body =>
    split at ok
    next rev found =>
      dsimp only at ok
      split at ok
      next good =>
        obtain ⟨nonempty,hex⟩ := Bool.and_eq_true_iff.mp good
        refine ⟨rev.reverse,congrArg (fun t => 92 :: 117 :: 123 :: t) (reversed found),
          Bool.eq_false_iff.mpr (by intro bad;rw [bad] at nonempty;cases nonempty),hex,?_⟩
        split at ok
        next n dec =>
          split at ok
          next bound => cases ok; exact .quantifier (decimal_iff.mp dec) bound
          next => cases ok
        next dec =>
          cases ok
          exact .text (by intro n h; have e := decimal_iff.mpr h;rw [dec] at e;cases e)
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpBraced
