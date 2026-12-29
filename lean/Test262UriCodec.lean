import Test262UriCodecDecode

/-!
General corollaries. Malformed input cannot be salvaged by changing the preserve set. For reserved ASCII the original hex spelling, including case, is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

theorem Escapes.change (step : Escapes m s part rest) (other : Mode) :
    ∃ out, Escapes other s out rest := by
  cases step with
  | ascii hit lt => exact ⟨_,.ascii hit lt⟩
  | unicode hit large start read ok => exact ⟨_,.unicode hit large start read ok⟩

theorem prepend_error (x : Result) : prepend s x = .uriError ↔ x = .uriError := by
  cases x with
  | normal => exact ⟨fun h => (by cases h),fun e => by cases e⟩
  | uriError => exact Iff.rfl

theorem Decodes.error_change (run : Decodes m s r) (bad : r = .uriError) (other : Mode) :
    Decodes other s .uriError := by
  induction run with
  | done => cases bad
  | unit raw _ ih => exact .unit raw (ih ((prepend_error _).mp bad))
  | fail malformed => exact .fail malformed
  | escape ok _ ih =>
    obtain ⟨part,first⟩ := ok.change other
    exact .escape first (ih ((prepend_error _).mp bad))

theorem error_iff (m other : Mode) (s : Text) :
    decode m s = some .uriError ↔ decode other s = some .uriError := by
  rw [decode_iff,decode_iff]
  exact ⟨fun step => step.error_change rfl other,fun step => step.error_change rfl m⟩

theorem raw (m : Mode) (clear : ∀ u ∈ s, u ≠ 37) : decode m s = some (.normal s) := by
  obtain ⟨r,ok⟩ := total m s
  rw [ok,(decode_iff.mp ok).raw clear]

theorem bad_tail (bad : Malformed s) (m : Mode) : decode m (37::s) = some .uriError :=
  decode_iff.mpr (.fail bad)

theorem byte (m : Mode) (small : n < 128) :
    decode m (escape n) =
      some (.normal (if preserve m n then escape n else [n])) := by
  have read := octet_escape (Nat.lt_trans small (by decide : 128 < 256))
  have run : Decodes m (escape n)
      (prepend (single m (hex (n/16)) (hex (n%16)) n) (.normal [])) :=
    .escape (.ascii read small) .done
  rw [decode_iff.mpr run,prepend,List.append_nil]
  rfl

theorem component (small : n < 128) :
    decode .component (escape n) = some (.normal [n]) := byte .component small

theorem kept (read : octet a b = some n) (small : n < 128)
    (reservedByte : preserve .uri n = true) :
    decode .uri [37,a,b] = some (.normal [37,a,b]) := by
  have run : Decodes .uri [37,a,b] (prepend (single .uri a b n) (.normal [])) :=
    .escape (.ascii read small) .done
  rw [decode_iff.mpr run,single,ite_eq_left reservedByte]
  rfl

end JsProof.Test262.UriCodec
