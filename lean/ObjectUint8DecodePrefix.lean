import ObjectUint8DecodeRound

/-!
Any complete encoded prefix of a byte string is committed before inspecting the next quantum. Exact destination exhaustion and failure in the next quantum return different flags for identical bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4136

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

/-- A prefix ending at a complete three-octet boundary. -/
inductive Whole : List Nat → Prop where
  | nil : Whole []
  | step : x < 256 → y < 256 → z < 256 → Whole xs → Whole (x::y::z::xs)

def prepend (xs : List Nat) (n : Nat) (r : Decoded) :=
  Decoded.mk (n+r.read) (xs++r.bytes) r.syntaxError

variable {url : Bool} {mode : Tail} {xs : List Nat} {s : Text} {cap : Nat}

theorem Whole.behavior (ok : Whole xs) (s : Text) (cap : Nat) :
    decode url mode (encode url false xs ++ s) (cap+xs.length) =
      prepend xs (encode url false xs).length (decode url mode s cap) := by
  induction ok with
  | nil =>
    simp only [encode,List.nil_append,prepend,List.length_nil,Nat.zero_add,Nat.add_zero]
  | @step x y z xs hx hy hz _ ih =>
    have run := full_steps (inverse url (first_bound hx)) (inverse url (second_bound x hy))
      (inverse url (third_bound y hz)) (inverse url (fourth_bound z)) (decode_iff.mp ih)
    rw [high_first _ hy,mid_second hy hz,low_third hz] at run
    apply decode_iff.mpr
    rw [prepend,encode]
    simp only [List.length_cons,List.cons_append]
    rw [commit,prepend,← Nat.add_assoc 4,Nat.add_comm 4] at run
    exact run

theorem Whole.at_limit (ok : Whole xs) (s : Text) :
    decode url mode (encode url false xs ++ s) xs.length =
      ⟨(encode url false xs).length,xs,false⟩ := by
  have done := ok.behavior (url := url) (mode := mode) s 0
  rw [Nat.zero_add,no_capacity,prepend,halt,Nat.add_zero,List.append_nil] at done
  exact done

theorem Whole.bad_suffix (ok : Whole xs) (rejected : decode url mode s cap = halt true) :
    decode url mode (encode url false xs ++ s) (cap+xs.length) =
      ⟨(encode url false xs).length,xs,true⟩ := by
  rw [ok.behavior,rejected,prepend,halt,Nat.add_zero,List.append_nil]

theorem equal_then_invalid (a b : Nat) (spaceFalse : space u = false) (bad : u ≠ 61) :
    advance url cap (.needPad a b) u = .stop true := by
  rw [advance,spaceFalse,ite_eq_right (by decide : ¬false = true),ite_eq_right bad]
  cases digit url u <;> rfl

theorem partial_drop (a b : Nat) (n : Nat) : finish .stop n (.needPad a b) = halt false := rfl
theorem partial_strict (a b : Nat) (n : Nat) : finish .strict n (.needPad a b) = halt true := rfl

theorem strict_bits2 (a n : Nat) (bad : b % 16 ≠ 0) :
    finish .strict n (.padded2 a b) = halt true := by
  rw [finish,ite_eq_left ⟨rfl,bad⟩]

theorem strict_bits3 (a b n : Nat) (bad : c % 4 ≠ 0) :
    finish .strict n (.padded3 a b c) = halt true := by
  rw [finish,ite_eq_left ⟨rfl,bad⟩]

end JsProof.Objects.Uint8Text.Base64
