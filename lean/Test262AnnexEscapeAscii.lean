import Test262AnnexEscapeRound

/-!
The whole result of escape uses only ASCII code units. The output of either operation is a valid UTF-16 value when its input is valid.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open UriCodec (hex octet octet_escape octet_lt)

def Ascii (t : Text) := ∀ x ∈ t, x < 128

theorem plain_lt {u} (accepted : plain u = true) : u < 128 := by
  rw [plain,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at accepted
  rcases accepted with (((h|h)|h)|h)
  · exact Nat.lt_of_le_of_lt h.2 (by decide)
  · exact Nat.lt_of_le_of_lt h.2 (by decide)
  · exact Nat.lt_of_le_of_lt h.2 (by decide)
  · rcases h with h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem hex_lt {n} (small : n < 16) : hex n < 128 := by
  rw [hex]
  split
  · exact Nat.lt_trans (Nat.add_lt_add_right small 48) (by decide)
  · exact Nat.lt_trans (Nat.add_lt_add_right small 55) (by decide)

theorem Ascii.cons {xs x} (ascii : Ascii xs) (small : x < 128) : Ascii (x::xs) := by
  intro v here
  cases here with
  | head => exact small
  | tail _ mem => exact ascii _ mem

theorem Ascii.pair {xs u} (ascii : Ascii xs) (small : u < 256) :
    Ascii (hex (u/16)::hex (u%16)::xs) :=
  (ascii.cons (hex_lt (Nat.mod_lt _ (by decide : 0 < 16)))).cons
    (hex_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr small))

theorem Encodes.ascii {s t} (e : Encodes s t) (valid : Text.Valid s) : Ascii t := by
  induction e with
  | nil => exact fun _ h => nomatch h
  | pass allowed n ih => exact (ih (validTail valid)).cons (plain_lt allowed)
  | byte no small n ih => exact ((ih (validTail valid)).pair small).cons (by decide)
  | unit no large n ih =>
    have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (show _ < 256 * 256 from valid _ (.head _))
    exact ((((ih (validTail valid)).pair (Nat.mod_lt _ (by decide : 0 < 256))).pair hi).cons
      (by decide)).cons (by decide)

theorem ascii_escaped {s : Text} (valid : Text.Valid s) : Ascii (escape s) :=
  (encodes s).ascii valid

theorem valid_escaped {s : Text} (valid : Text.Valid s) : Text.Valid (escape s) :=
  fun u hit => Nat.lt_trans (ascii_escaped valid u hit) (by decide)

theorem valid_unescaped {s : Text} (valid : Text.Valid s) : Text.Valid (unescape s) :=
  (unescape_iff.mp rfl).valid valid

end JsProof.Test262.AnnexEscape
