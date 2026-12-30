import Test262AnnexEscapeDecode

/-!
Encoding is injective on UTF-16 strings. The inverse statement quantifies over every valid input and imposes no pairing requirement. Output uses one, three or six ASCII code units per input unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open UriCodec (hex octet octet_escape octet_lt)

inductive Encodes : Text → Text → Prop where
  | nil : Encodes [] []
  | pass (allowed : plain u = true) (next : Encodes xs out) :
      Encodes (u::xs) (u::out)
  | byte (convert : plain u = false) (small : u < 256) (next : Encodes xs out) :
      Encodes (u::xs) (37::hex (u/16)::hex (u%16)::out)
  | unit (convert : plain u = false) (large : 256 ≤ u) (next : Encodes xs out) :
      Encodes (u::xs) (37::117::hex (u/256/16)::hex (u/256%16)::
        hex (u%256/16)::hex (u%256%16)::out)

theorem Encodes.run {s t} (proof : Encodes s t) : escape s = t := by
  induction proof with
  | nil => rfl
  | pass ok next ih =>
    rw [escape,emit,ite_eq_left ok,ih]
    rfl
  | byte no small next ih =>
    rw [escape,emit,no,ite_eq_right (by decide),ite_eq_left small,ih]
    rfl
  | unit no large next ih =>
    rw [escape,emit,no,ite_eq_right (by decide),ite_eq_right (Nat.not_lt_of_ge large),ih]
    rfl

theorem encodes (s : Text) : Encodes s (escape s) := by
  induction s with
  | nil => exact .nil
  | cons u xs ih =>
    rw [escape,emit]
    cases ok : plain u with
    | true => exact .pass ok ih
    | false =>
      by_cases small : u < 256
      · rw [ite_eq_right (by decide),ite_eq_left small]
        exact .byte ok small ih
      · rw [ite_eq_right (by decide),ite_eq_right small]
        exact .unit ok (Nat.le_of_not_lt small) ih

theorem escape_iff {s t} : escape s = t ↔ Encodes s t :=
  ⟨fun h => h ▸ encodes s,fun e => e.run⟩

theorem Encodes.inverse {s t} (e : Encodes s t) (valid : Text.Valid s) : Decodes t s := by
  induction e with
  | nil => exact .nil
  | pass ok next ih =>
    rename_i u xs out
    have ne : u ≠ 37 := by
      intro h
      rw [h] at ok
      cases ok
    exact .cons (.ordinary ne) (ih (validTail valid))
  | byte no small next ih =>
    exact .cons (.translated (.pair (octet_escape small))) (ih (validTail valid))
  | unit no large next ih =>
    exact .cons (.translated (.quad (four_hex (valid _ (.head _))))) (ih (validTail valid))

theorem roundtrip {s : Text} (valid : Text.Valid s) : unescape (escape s) = s :=
  unescape_iff.mpr ((encodes s).inverse valid)

theorem injective {s t : Text} (a : Text.Valid s) (b : Text.Valid t)
    (same : escape s = escape t) : s = t :=
  (roundtrip a).symm.trans ((congrArg unescape same).trans (roundtrip b))

theorem Encodes.bounded {s t} (e : Encodes s t) :
    s.length ≤ t.length ∧ t.length ≤ s.length * 6 := by
  induction e with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | pass a n ih =>
    rw [List.length_cons,List.length_cons,Nat.succ_mul]
    exact ⟨Nat.succ_le_succ ih.1,Nat.add_le_add ih.2 (by decide)⟩
  | byte a b n ih =>
    rw [List.length_cons,List.length_cons,List.length_cons,List.length_cons,Nat.succ_mul]
    have a := Nat.add_le_add ih.1 (by decide : 1 ≤ 3)
    have b := Nat.add_le_add ih.2 (by decide : 3 ≤ 6)
    exact ⟨a,b⟩
  | unit a b n ih =>
    rw [List.length_cons,List.length_cons,List.length_cons,List.length_cons,
      List.length_cons,List.length_cons,List.length_cons,Nat.succ_mul]
    have a := Nat.add_le_add ih.1 (by decide : 1 ≤ 6)
    have b := Nat.add_le_add ih.2 (Nat.le_refl 6)
    exact ⟨a,b⟩

end JsProof.Test262.AnnexEscape
