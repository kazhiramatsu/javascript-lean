import Test262UriWriteScalar

/-!
For any non-ASCII Unicode scalar, both URI encoders yield the same spelling and the corresponding decoder recovers the original UTF-16 units. This theorem does not presume that the actual three-entry source tables enumerate all pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape)
open UriEncode (Spelled cont trail two three four)
open UriBits (Extract extract)
open UriSurrogates (Make make_one make_two encoder indexed array)
open UriLiteral (Call)
open UriOctets (Val num op Exact Formatted format left right)
open NumericSpaces (Steps)

/-- Independent of the particular sampled low or high units in a fixture. -/
theorem supplementary (m : Mode) (lo : 65536 ≤ cp) (hi : cp < 0x110000) :
    ∃ vs, Compared m vs (Text.encode cp) (four cp) := by
  have joined := Text.encoded_pair lo hi
  have q := pair m joined
  have pointOK := Text.codePointAt_encode hi
  rw [Text.encode,ite_eq_right (Nat.not_lt_of_ge lo),
      UriEncode.full_point joined (s:=[])] at pointOK
  have same := Option.some.inj pointOK
  rw [Text.encode,ite_eq_right (Nat.not_lt_of_ge lo)]
  exact ⟨_,congrArg four same ▸ q.body⟩

theorem complete (m : Mode) (nonascii : 128 ≤ cp) (valid : UriEncode.scalar cp) :
    ∃ vs, Compared m vs (Text.encode cp) (UriEncode.print cp) := by
  cases Nat.lt_or_ge cp 2048 with
  | inl hi =>
    have bmp : cp < 65536 := Nat.lt_trans hi (by decide)
    rw [Text.encode,ite_eq_left bmp,(Spelled.twoOctets nonascii hi).output]
    exact ⟨_,short m nonascii hi⟩
  | inr lo =>
    cases Nat.lt_or_ge cp 65536 with
    | inl hi =>
      rw [Text.encode,ite_eq_left hi,(Spelled.threeOctets lo hi valid.2).output]
      exact ⟨_,medium m lo hi valid.2⟩
    | inr high =>
      rw [(Spelled.fourOctets high valid.1).output]
      exact supplementary m high valid.1

theorem both (nonascii : 128 ≤ cp) (valid : UriEncode.scalar cp) :
    ∀ m, Call (encoder m) (Text.encode cp) (.normal (UriEncode.print cp)) ∧
      Call (UriSurrogates.decoder m) (UriEncode.print cp) (.normal (Text.encode cp)) := by
  intro m
  obtain ⟨_,proof⟩ := complete m nonascii valid
  exact ⟨proof.encoded,proof.inverse⟩

end JsProof.Test262.UriWrite
