import ObjectUint8Text
import ObjectRegExpEscapeHex

/-!
ECMA-262 (2026) §23.3.3.8. Test parity before checking destination capacity. Invalid pairs stop decoding without discarding the previously emitted bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Uint8Text.Hex
open JsProof.Values

open JsProof.Test262
open RegExpEscape (byte readByte hex)

def empty : Decoded := ⟨0,[],false⟩
def fail : Decoded := ⟨0,[],true⟩
def emit (b : Nat) (r : Decoded) : Decoded := ⟨r.read+2,b::r.bytes,r.syntaxError⟩

def scan : Text → Nat → Decoded
  | _,0 => empty
  | [],_+1 => empty
  | [_],_+1 => fail
  | a::b::rest,n+1 =>
    match readByte a b with
    | none => fail
    | some value => emit value (scan rest n)

def decode (input : Text) (limit : Nat := 2^53-1) :=
  if input.length % 2 = 0 then scan input limit else fail

/-- One full decoding iteration reads and writes atomically in the
mathematical state. This does not assume concurrent atomic stores. -/
inductive Scan : Text → Nat → Decoded → Prop where
  | capacity : Scan s 0 empty
  | endOfInput : Scan [] (n+1) empty
  | incomplete : Scan [a] (n+1) fail
  | illegal : readByte a b = none → Scan (a::b::s) (n+1) fail
  | pair : readByte a b = some v → Scan s n r → Scan (a::b::s) (n+1) (emit v r)

inductive Decodes (s : Text) (n : Nat) : Decoded → Prop where
  | odd : s.length % 2 ≠ 0 → Decodes s n fail
  | even : s.length % 2 = 0 → Scan s n r → Decodes s n r

theorem scan_run (s : Text) (n : Nat) : Scan s n (scan s n) := by
  induction n generalizing s with
  | zero => rw [scan]; exact .capacity
  | succ n ih =>
    match s with
    | [] => exact .endOfInput
    | [a] => exact .incomplete
    | a::b::rest =>
      rw [scan]
      cases h : readByte a b with
      | none => exact .illegal h
      | some v => exact .pair h (ih rest)

theorem Scan.run (ok : Scan s n r) : scan s n = r := by
  induction ok with
  | capacity => rw [scan]
  | endOfInput | incomplete => rfl
  | illegal err => rw [scan,err]
  | pair hit _ ih => rw [scan,hit,ih]

theorem decode_iff : decode s n = r ↔ Decodes s n r := by
  rw [decode]
  constructor
  · intro eq
    split at eq
    next yes => cases eq; exact .even yes (scan_run _ _)
    next no => cases eq; exact .odd no
  · intro ok
    cases ok with
    | odd no => exact ite_eq_right no
    | even yes step => rw [ite_eq_left yes]; exact step.run

theorem Decodes.unique (a : Decodes s n r) (b : Decodes s n t) : r = t :=
  (decode_iff.mpr a).symm.trans (decode_iff.mpr b)

theorem nibble {n u : Nat} (h : NumericText.digit 16 u = some n) : n < 16 := by
  have inside (v : Nat) (yes : (if v < 16 then some v else none) = some n) : n < 16 := by
    split at yes
    next small => cases yes; exact small
    · cases yes
  rw [NumericText.digit] at h
  exact inside _ h

theorem hex_value {a b v : Nat} (h : readByte a b = some v) :
    ∃ i j, NumericText.digit 16 a = some i ∧ NumericText.digit 16 b = some j ∧ v = 16*i+j ∧ v < 256 := by
  rw [readByte] at h
  cases hi : NumericText.digit 16 a with
  | none => rw [hi] at h; cases h
  | some i =>
    cases lo : NumericText.digit 16 b with
    | none => rw [hi,lo] at h; cases h
    | some j =>
      rw [hi,lo] at h
      cases h
      refine ⟨_,_,rfl,rfl,rfl,?_⟩
      have bound : 16*i ≤ 16*15 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (nibble hi))
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (nibble lo) (16*i))
        (Nat.add_le_add_right bound 16)

theorem Scan.bounds (ok : Scan s n r) :
    Bounded s.length n r ∧ r.read = 2*r.written := by
  induction ok with
  | capacity | endOfInput | incomplete | illegal =>
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _,fun _ h => nomatch h⟩,rfl⟩
  | pair byteHit _ ih =>
    obtain ⟨_,_,_,_,_,upper⟩ := hex_value byteHit
    refine ⟨⟨Nat.add_le_add_right ih.1.chars 2,Nat.succ_le_succ ih.1.writes,
      octets_cons.mpr ⟨upper,ih.1.octets⟩⟩,?_⟩
    rw [emit,Decoded.written,List.length_cons,Nat.mul_succ]
    exact congrArg (· + 2) ih.2

theorem Decodes.bounds (ok : Decodes s n r) :
    Bounded s.length n r ∧ r.read = 2*r.written := by
  cases ok with
  | odd => exact ⟨⟨Nat.zero_le _,Nat.zero_le _,fun _ h => nomatch h⟩,rfl⟩
  | even _ step => exact step.bounds

theorem odd_length (s : Text) (limit : Nat) (bad : s.length % 2 ≠ 0) :
    decode s limit = fail := decode_iff.mpr (.odd bad)

end JsProof.Objects.Uint8Text.Hex
