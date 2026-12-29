import Test262UriCodecTail

/-!
UTF-8 lead classes, exactly escaped continuation bytes, shortest-form minima and Unicode scalar exclusions. Percent-encoded reserved characters retain their original hex spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

structure Lead where
  more : Nat
  payload : Nat
  minimum : Nat
  deriving Repr,DecidableEq,Lean.ToExpr

def lead (b : Nat) : Option Lead :=
  if b < 192 then none else
  if b < 224 then some ⟨1,b-192,128⟩ else
  if b < 240 then some ⟨2,b-224,2048⟩ else
  if b < 248 then some ⟨3,b-240,65536⟩ else none

inductive Starts (b : Nat) : Lead → Prop where
  | two (lo : 192 ≤ b) (hi : b < 224) : Starts b ⟨1,b-192,128⟩
  | three (lo : 224 ≤ b) (hi : b < 240) : Starts b ⟨2,b-224,2048⟩
  | four (lo : 240 ≤ b) (hi : b < 248) : Starts b ⟨3,b-240,65536⟩

theorem lead_iff : lead b = some l ↔ Starts b l := by
  constructor
  · intro ok
    rw [lead] at ok
    split at ok
    next => cases ok
    next lo =>
      split at ok
      next hi => cases ok; exact .two (Nat.le_of_not_lt lo) hi
      next m =>
        split at ok
        next hi => cases ok; exact .three (Nat.le_of_not_lt m) hi
        next n =>
          split at ok
          next hi => cases ok; exact .four (Nat.le_of_not_lt n) hi
          next => cases ok
  · intro start
    rw [lead]
    cases start with
    | two lo hi => rw [ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_left hi]
    | three lo hi =>
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 192 ≤ 224) lo)),
        ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_left hi]
    | four lo hi =>
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 192 ≤ 240) lo)),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 224 ≤ 240) lo)),
        ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_left hi]

def Valid (l : Lead) (cp : Nat) : Prop :=
  l.minimum ≤ cp ∧ cp < 0x110000 ∧ (cp < 0xD800 ∨ 0xE000 ≤ cp)

instance validDecidable (l : Lead) (cp : Nat) : Decidable (Valid l cp) := by
  unfold Valid; infer_instance

def emit (l : Lead) (s : Text) : Option (Text × Text) := do
  let (cp,rest) ← pull l.more l.payload s
  if Valid l cp then some (Text.encode cp,rest) else none

theorem emit_iff : emit l s = some (part,rest) ↔
    ∃ cp, Pull l.more l.payload s cp rest ∧ Valid l cp ∧ part = Text.encode cp := by
  rw [emit]
  constructor
  · intro ok
    cases hit : pull l.more l.payload s with
    | none => rw [hit] at ok; cases ok
    | some pair =>
      obtain ⟨cp,r⟩ := pair
      rw [hit] at ok
      change (if Valid l cp then some (Text.encode cp,r) else none) = _ at ok
      split at ok
      next valid =>
        cases ok
        exact ⟨cp,pull_iff.mp hit,valid,rfl⟩
      next => cases ok
  · rintro ⟨cp,read,valid,rfl⟩
    rw [read.eval]
    exact ite_eq_left valid

def single (m : Mode) (a b n : Nat) : Text :=
  if preserve m n then [37,a,b] else [n]

def expand (m : Mode) (a b n : Nat) (s : Text) : Option (Text × Text) :=
  if n < 128 then some (single m a b n,s)
  else do emit (← lead n) s

def escaped (m : Mode) : Text → Option (Text × Text)
  | a::b::s => do expand m a b (← octet a b) s
  | _ => none

theorem escaped_hit (hit : octet a b = some n) :
    escaped m (a::b::s) = expand m a b n s := by rw [escaped,hit];rfl

theorem escaped_bad (hit : octet a b = none) :
    escaped m (a::b::s) = none := by rw [escaped,hit];rfl

theorem expand_more (large : 128 ≤ n) (start : lead n = some l) :
    expand m a b n s = emit l s := by
  rw [expand,ite_eq_right (Nat.not_lt_of_ge large),start]
  rfl

theorem escaped_invalid (hit : octet a b = some n) (large : 128 ≤ n) (bad : lead n = none) :
    escaped m (a::b::s) = none := by
  rw [escaped_hit hit,expand,ite_eq_right (Nat.not_lt_of_ge large),bad]
  rfl

theorem emit_bad (bad : pull l.more l.payload s = none) : emit l s = none := by
  rw [emit,bad]
  rfl

theorem emit_illegal (read : Pull l.more l.payload s cp rest) (bad : ¬ Valid l cp) :
    emit l s = none := by
  rw [emit,read.eval]
  exact ite_eq_right bad

end JsProof.Test262.UriCodec
