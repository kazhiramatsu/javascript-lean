import Test262NumericRadixCheck

/-!
In the fixed list the radix also identifies the ordinal of the assertion. The Number call on an already numeric positive integral value is the identity. Loops read every requested dense slot explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
open JsProof.Values JsProof.Values.Binary64
open NumericPrefix (Policy prescribed literal select digits Reads choose Call)
open NumericSpaces (checks Steps sequence entry)

/-- Constant text, indexed text with a fixed suffix, indexed text with the
following digit as terminator, or nine explicit assertions in source order. -/
inductive Program where
  | constant (s : Text)
  | terminated (alphabet : List Text) (suffix : Text)
  | neighbor (alphabet : List Text)
  | statements (args : List (Text × Nat))
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.stop : Program → Nat
  | .constant _ | .terminated .. => 37
  | .neighbor _ => 36
  | .statements _ => 11

def Program.counter : Program → Option Nat
  | .statements _ => none
  | other => some other.stop

def Program.ready : Program → Bool
  | .constant _ => true
  | .terminated xs _ | .neighbor xs => decide (xs.length = 35)
  | .statements args => decide (args.length = 9)

def argument : List (Text × Nat) → Nat → Option (Text × Nat)
  | [],_ => none
  | v::_,0 => some v
  | _::as,k+1 => argument as k

theorem argument_index {args i v} (ok : argument args i = some v) :
    ∃ h : i < args.length, args[i] = v := by
  induction args generalizing i with
  | nil => cases ok
  | cons a args ih =>
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ _,Option.some.inj ok⟩
    | succ i =>
      obtain ⟨h,e⟩ := ih ok
      exact ⟨Nat.succ_lt_succ h,e⟩

def Program.event (a : Program) (i : Nat) : Option Event :=
  match a with
  | .constant s => some ⟨s,i,false,i⟩
  | .terminated xs t => do
      let s ← entry xs (i-2)
      return ⟨s ++ t,i,false,i-1⟩
  | .neighbor xs => do
      let s ← entry xs (i-2)
      let t ← entry xs (i-1)
      return ⟨s ++ t,i,false,i-1⟩
  | .statements args => do
      let (s,n) ← argument args (i-2)
      return ⟨s,i,false,n⟩

theorem neighboring (ok : Program.event (.neighbor xs) i = some e) :
    ∃ (l : i-2 < xs.length) (r : i-1 < xs.length),
      e = ⟨xs[i-2] ++ xs[i-1],i,false,i-1⟩ := by
  rw [Program.event] at ok
  cases h : entry xs (i-2) with
  | none => rw [h] at ok; cases ok
  | some s =>
    cases g : entry xs (i-1) with
    | none => rw [h,g] at ok; cases ok
    | some t =>
      obtain ⟨l,ls⟩ := NumericSpaces.selected h
      obtain ⟨r,rs⟩ := NumericSpaces.selected g
      rw [h,g] at ok
      exact ⟨l,r,by rw [ls,rs]; exact (Option.some.inj ok).symm⟩

theorem from_statement (ok : Program.event (.statements args) i = some e) :
    ∃ h : i-2 < args.length, e = ⟨args[i-2].1,i,false,args[i-2].2⟩ := by
  rw [Program.event] at ok
  cases hit : argument args (i-2) with
  | none => rw [hit] at ok; cases ok
  | some pair =>
    obtain ⟨h,eq⟩ := argument_index hit
    rw [hit] at ok
    refine ⟨h,?_⟩
    rw [eq]
    exact (Option.some.inj ok).symm

theorem exact_offset (lo : 2 ≤ i) (hi : i ≤ 36) :
    (Number.ofNat (i-2)).finiteUnits = some (false,(i-2)*2^1074) ∧
    (Number.ofNat (i-1)).finiteUnits = some (false,(i-1)*2^1074) ∧
    (i-2)+1 = i-1 ∧ i-1+1 = i := by
  have bound : i ≤ 2^53 := Nat.le_trans hi (by decide)
  have e : i-1+1 = i := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) lo)
  have two := Nat.sub_add_cancel lo
  exact ⟨Number.natural_exact (Nat.le_trans (Nat.sub_le _ _) bound),
    Number.natural_exact (Nat.le_trans (Nat.sub_le _ _) bound),
    Nat.succ.inj (two.trans e.symm),e⟩

def Program.accept (a : Program) (i : Nat) :=
  match a.event i with
  | some e => e.check
  | none => false

def Program.Row (a : Program) (i : Nat) :=
  ∃ e, a.event i = some e ∧ e.Good

theorem Program.row_iff (a : Program) (i : Nat) : a.accept i = true ↔ a.Row i := by
  rw [accept,Row]
  constructor
  · intro h
    split at h
    next e ok => exact ⟨e,ok,Event.checked.mp h⟩
    next => cases h
  · rintro ⟨e,ok,good⟩
    rw [ok]
    exact Event.checked.mpr good

end JsProof.Test262.NumericRadix
