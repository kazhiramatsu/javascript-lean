import ObjectUint8Hex

/-!
Lowercase encoding by two zero-padded digits, an arbitrary-length round trip, and the precedence of length, capacity and invalid data checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Uint8Text.Hex
open JsProof.Values

open RegExpEscape (byte readByte hex)

def encode : List Nat → Text
  | [] => []
  | b::bs => byte b ++ encode bs

theorem encoded_length (xs : List Nat) : (encode xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [encode,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

def joined (xs : List Nat) (tail : Decoded) :=
  Decoded.mk (tail.read + 2 * xs.length) (xs ++ tail.bytes) tail.syntaxError

theorem emit_joined (v : Nat) (vs : List Nat) (r : Decoded) :
    emit v (joined vs r) = joined (v::vs) r := by
  rw [emit,joined,joined,List.length_cons,Nat.mul_succ,Nat.add_assoc]
  rfl

theorem scan_prefix (ok : Octets xs) (tail : Text) (n : Nat) :
    scan (encode xs ++ tail) (n + xs.length) = joined xs (scan tail n) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨oct,rest⟩ := octets_cons.mp ok
    change scan (hex (v / 16) :: hex (v % 16) :: (encode vs ++ tail))
      ((n + vs.length)+1) = _
    rw [scan,RegExpEscape.byte_exact oct,ih rest]
    exact emit_joined _ _ _

theorem prefix_parity (xs : List Nat) (tail : Text) :
    (encode xs ++ tail).length % 2 = tail.length % 2 := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change ((encode vs ++ tail).length + 2) % 2 = _
    rw [Nat.add_mod_right,ih]

/-- A bad pair at the first uncovered position of an even-length input
yields an abrupt completion with the entire earlier prefix committed. -/
theorem invalid_after (ok : Octets xs) (bad : readByte a b = none)
    (even : t.length % 2 = 0) (n : Nat) :
    decode (encode xs ++ (a::b::t)) (n+1+xs.length) = ⟨2*xs.length,xs,true⟩ := by
  have parity : (a::b::t).length % 2 = 0 := by
    change (t.length+2) % 2 = 0
    rw [Nat.add_mod_right,even]
  rw [decode,prefix_parity,ite_eq_left parity,scan_prefix ok,scan,bad]
  simp only [joined,fail,Nat.zero_add,List.append_nil]

/-- Even garbage beyond a full target is never inspected. -/
theorem capacity_stop (ok : Octets xs) (even : t.length % 2 = 0) :
    decode (encode xs ++ t) xs.length = ⟨2*xs.length,xs,false⟩ := by
  have start := scan_prefix ok t 0
  rw [Nat.zero_add,(show scan t 0 = empty from Scan.capacity.run)] at start
  rw [decode,prefix_parity,ite_eq_left even,start]
  simp only [joined,empty,Nat.zero_add,List.append_nil]

theorem roundtrip (ok : Octets xs) (fits : xs.length ≤ n) :
    decode (encode xs) n = ⟨2*xs.length,xs,false⟩ := by
  have start := scan_prefix ok [] (n-xs.length)
  have blank (m : Nat) : scan [] m = empty := by cases m <;> rfl
  have parity := prefix_parity xs []
  rw [List.append_nil] at parity
  rw [List.append_nil,Nat.sub_add_cancel fits,blank] at start
  rw [decode,parity,ite_eq_left (show ([]:Text).length % 2 = 0 by rfl),start]
  simp only [joined,empty,Nat.zero_add,List.append_nil]

end JsProof.Objects.Uint8Text.Hex
