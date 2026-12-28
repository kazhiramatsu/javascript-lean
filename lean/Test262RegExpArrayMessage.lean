import ObjectStringPlus
import Test262RegExpArrayCheck

/-! A Test262 assertion can evaluate a String plus the loop counter
as its final argument. Validate that conversion at every visited index
and preserve the exact result heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrayMessage
open Objects
open Values (Text)
open StringScripts (World operations)
open RegExpArray (Pair Iterated Compared guardAt)
open RegExpExecArguments (Saw)

inductive Message where
  | missing
  | fixed (s : Text)
  | indexed (s : Text)
  deriving Lean.ToExpr

def indexValue (i : Nat) := Objects.Value.primitive (.number (.ofNat i))

def emits (h : World) (i : Nat) : Message → Bool
  | .missing => true
  | .fixed s => Strings.allowed s
  | .indexed s => (Strings.Plus.add operations h s (indexValue i)).isSome

inductive Emitted (h : World) (i : Nat) : Message → Prop where
  | missing : Emitted h i .missing
  | fixed : Text.Representable s → Emitted h i (.fixed s)
  | indexed : Strings.Plus.Adds operations h s (indexValue i) z h →
      Text.Representable z → Emitted h i (.indexed s)

theorem emitted (ok : emits h i m = true) : Emitted h i m := by
  cases m with
  | missing => exact .missing
  | fixed _ => exact .fixed (Strings.allowed_iff.mp ok)
  | indexed s =>
    rw [emits] at ok
    cases hit : Strings.Plus.add operations h s (indexValue i) with
    | none => rw [hit] at ok;cases ok
    | some w =>
      obtain ⟨z,t⟩ := w
      have run := Strings.Plus.add_iff.mp hit
      obtain ⟨v,r,coerced,_,_,valid⟩ := Strings.Plus.normal run
      have same := Conversion.Exotic.run_iff.mpr coerced
      cases same
      exact .indexed run valid

def all (h : World) (m : Message) : Nat → Bool
  | 0 => true
  | n+1 => all h m n && emits h n m

theorem each (ok : all h m n = true) (less : i < n) : Emitted h i m := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ less)
  | succ n ih =>
    obtain ⟨prior,now⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ less) with
    | inl eq => subst i;exact emitted now
    | inr lt => exact ih prior lt

inductive Reported (h : World) (p : Pair) (n : Nat) (m : Message) : Nat → Prop where
  | done : Saw h p.expected Assign.lengthKey (.number (.ofNat n)) →
      guardAt n n = false → Reported h p n m n
  | next : Saw h p.expected Assign.lengthKey (.number (.ofNat n)) →
      guardAt i n = true → Compared h p (Assign.indexKey i) → Emitted h i m →
      Reported h p n m (i+1) → Reported h p n m i

theorem report (loop : Iterated h p n i) (ok : all h m n = true) :
    i ≤ n ∧ Reported h p n m i := by
  induction loop with
  | done len stop => exact ⟨Nat.le_refl _,.done len stop⟩
  | step len test values _ ih =>
    exact ⟨Nat.le_trans (Nat.le_succ _) ih.1,.next len test values (each ok ih.1) ih.2⟩

end JsProof.Test262.RegExpArrayMessage
