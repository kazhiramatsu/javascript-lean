import Test262UriCodecEscape

/-!
An exhaustive outcome classification for one percent escape. Rejection is independent of the reserved-character set. Four-byte scalars yield a UTF-16 pair with the same code point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

inductive Escapes (m : Mode) : Text → Text → Text → Prop where
  | ascii (hit : octet a b = some n) (small : n < 128) :
      Escapes m (a::b::s) (single m a b n) s
  | unicode (hit : octet a b = some n) (large : 128 ≤ n) (start : Starts n l)
      (read : Pull l.more l.payload s cp rest) (good : Valid l cp) :
      Escapes m (a::b::s) (Text.encode cp) rest

inductive Malformed : Text → Prop where
  | empty : Malformed []
  | short : Malformed [u]
  | nonhex (bad : octet a b = none) : Malformed (a::b::s)
  | invalid (hit : octet a b = some n) (large : 128 ≤ n) (bad : lead n = none) : Malformed (a::b::s)
  | missing (hit : octet a b = some n) (large : 128 ≤ n) (start : Starts n l)
      (bad : pull l.more l.payload s = none) : Malformed (a::b::s)
  | illegal (hit : octet a b = some n) (large : 128 ≤ n) (start : Starts n l)
      (read : Pull l.more l.payload s cp rest) (bad : ¬ Valid l cp) : Malformed (a::b::s)

theorem Escapes.value (ok : Escapes m s part rest) : escaped m s = some (part,rest) := by
  cases ok with
  | ascii hit small => rw [escaped_hit hit,expand,ite_eq_left small]
  | unicode hit large start read good =>
    rw [escaped_hit hit,expand_more large (lead_iff.mpr start)]
    exact emit_iff.mpr ⟨_,read,good,rfl⟩

theorem Malformed.reject (bad : Malformed s) (m : Mode) : escaped m s = none := by
  cases bad with
  | empty | short => rfl
  | nonhex no => exact escaped_bad no
  | invalid hit large no => exact escaped_invalid hit large no
  | missing hit large start no =>
    rw [escaped_hit hit,expand_more large (lead_iff.mpr start)]
    exact emit_bad no
  | illegal hit large start read no =>
    rw [escaped_hit hit,expand_more large (lead_iff.mpr start)]
    exact emit_illegal read no

theorem classified (m : Mode) (s : Text) :
    Malformed s ∨ ∃ part rest, Escapes m s part rest := by
  cases s with
  | nil => exact .inl .empty
  | cons a s =>
    cases s with
    | nil => exact .inl .short
    | cons b s =>
      cases h : octet a b with
      | none => exact .inl (.nonhex h)
      | some n =>
        cases Nat.lt_or_ge n 128 with
        | inl lt => exact .inr ⟨_,_,.ascii h lt⟩
        | inr large =>
          cases head : lead n with
          | none => exact .inl (.invalid h large head)
          | some l =>
            have start := lead_iff.mp head
            cases hit : pull l.more l.payload s with
            | none => exact .inl (.missing h large start hit)
            | some pair =>
              obtain ⟨cp,rest⟩ := pair
              have read := pull_iff.mp hit
              cases validDecidable l cp with
              | isFalse no => exact .inl (.illegal h large start read no)
              | isTrue yes => exact .inr ⟨_,_,.unicode h large start read yes⟩

theorem escaped_iff : escaped m s = some (part,rest) ↔ Escapes m s part rest := by
  refine ⟨?_,Escapes.value⟩
  intro ok
  rcases classified m s with bad|⟨a,b,hit⟩
  · cases ok.symm.trans (bad.reject m)
  · cases hit.value.symm.trans ok
    exact hit

theorem malformed_iff : escaped m s = none ↔ Malformed s := by
  refine ⟨?_,fun bad => bad.reject m⟩
  intro no
  rcases classified m s with bad|⟨a,b,hit⟩
  · exact bad
  · cases hit.value.symm.trans no

theorem Escapes.progress (hit : Escapes m s part rest) : rest.length ≤ s.length := by
  cases hit with
  | ascii => exact Nat.le_add_right _ 2
  | unicode _ _ _ read =>
    exact Nat.le_trans (pull_progress read.eval) (Nat.le_add_right _ 2)

theorem Escapes.supplementary (hit : Escapes m s part rest)
    (wide : s.length = rest.length + 11) :
    ∃ cp, 65536 ≤ cp ∧ cp < 0x110000 ∧ part = Text.encode cp ∧ part.length = 2 ∧
      Text.codePointAt part 0 = some cp := by
  have mismatch : ∀ k : Nat, rest.length + k + 2 = rest.length + 11 → k+2 = 11 :=
    fun k e => Nat.add_left_cancel ((Nat.add_assoc _ _ _).symm.trans e)
  cases hit with
  | ascii => cases mismatch 0 wide
  | @unicode a b n l tail cp _ _ _ start read good =>
    have size := read.width
    rw [List.length_cons,List.length_cons,size] at wide
    have k := mismatch _ wide
    cases start with
    | two | three => cases k
    | four =>
      have ge : 65536 ≤ cp := good.1
      exact ⟨cp,ge,good.2.1,rfl,by rw [Text.encode,ite_eq_right (Nat.not_lt_of_ge ge)];rfl,
        Text.codePointAt_encode good.2.1⟩

end JsProof.Test262.UriCodec
