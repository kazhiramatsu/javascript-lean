import Test262UriEncode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriEncode.Tests

open JsProof.Values

open UriCodec (Mode)
def literal (s : String) : Text := (JsProof.bytes s).map Char.toNat

example : encode .component [] = .normal [] := by kernel_rfl
example : encode .uri [58,47,47,35] = .normal [58,47,47,35] := by kernel_rfl
example : encode .component [58,47,47,35] = .normal (literal "%3A%2F%2F%23") := by kernel_rfl
example : encode .uri [37,65,49] = .normal (literal "%25A1") := by kernel_rfl
example : encode .uri (literal "-_.!~*'()") = .normal (literal "-_.!~*'()") := by kernel_rfl
example : encode .component (literal "a b") = .normal (literal "a%20b") := by kernel_rfl
example : encode .component [0xD801] = .uriError := by kernel_rfl
example : encode .uri [0xDC00] = .uriError := by kernel_rfl
example : encode .component [0xDFFF,0xDBFF] = .uriError := by kernel_rfl
example : encode .uri [0xD800,0xDA00,0xDD00] = .uriError := by kernel_rfl
example : encode .component [0xD800,0xDC00,0xD800] = .uriError := by kernel_rfl
example : encode .uri [65,0xDBFF,0xE000] = .uriError := by kernel_rfl
example : encode .uri [0xD83D,0xDE00] = .normal (literal "%F0%9F%98%80") := by kernel_rfl
example : encode .component [0xD800,0xDC00] = .normal (literal "%F0%90%80%80") := by kernel_rfl
example : encode .uri [0xDBFF,0xDFFF] = .normal (literal "%F4%8F%BF%BF") := by kernel_rfl
example : encode .component [0] = .normal (literal "%00") := by kernel_rfl
example : encode .component [127] = .normal (literal "%7F") := by kernel_rfl
example : encode .component [128] = .normal (literal "%C2%80") := by kernel_rfl
example : encode .component [2047] = .normal (literal "%DF%BF") := by kernel_rfl
example : encode .component [2048] = .normal (literal "%E0%A0%80") := by kernel_rfl
example : encode .component [55295] = .normal (literal "%ED%9F%BF") := by kernel_rfl
example : encode .component [57344] = .normal (literal "%EE%80%80") := by kernel_rfl
example : encode .component [65535] = .normal (literal "%EF%BF%BF") := by kernel_rfl

end JsProof.Test262.UriEncode.Tests

#print axioms JsProof.Test262.UriEncode.word
#print axioms JsProof.Test262.UriEncode.always
#print axioms JsProof.Test262.UriEncode.plain
#print axioms JsProof.Test262.UriEncode.plain_small
#print axioms JsProof.Test262.UriEncode.plain_ne
#print axioms JsProof.Test262.UriEncode.escaped_not_preserved
#print axioms JsProof.Test262.UriEncode.cont
#print axioms JsProof.Test262.UriEncode.trail
#print axioms JsProof.Test262.UriEncode.two
#print axioms JsProof.Test262.UriEncode.three
#print axioms JsProof.Test262.UriEncode.four
#print axioms JsProof.Test262.UriEncode.print
#print axioms JsProof.Test262.UriEncode.scalar
#print axioms JsProof.Test262.UriEncode.Spelled
#print axioms JsProof.Test262.UriEncode.spelled
#print axioms JsProof.Test262.UriEncode.Spelled.output
#print axioms JsProof.Test262.UriEncode.Spelled.valid
#print axioms JsProof.Test262.UriEncode.spelling_iff
#print axioms JsProof.Test262.UriEncode.cont_range
#print axioms JsProof.Test262.UriEncode.more
#print axioms JsProof.Test262.UriEncode.two_range
#print axioms JsProof.Test262.UriEncode.three_range
#print axioms JsProof.Test262.UriEncode.four_range
#print axioms JsProof.Test262.UriEncode.Spelled.inverse
#print axioms JsProof.Test262.UriEncode.pair_units
#print axioms JsProof.Test262.UriEncode.pair_valid
#print axioms JsProof.Test262.UriEncode.ordinary
#print axioms JsProof.Test262.UriEncode.single
#print axioms JsProof.Test262.UriEncode.encode
#print axioms JsProof.Test262.UriEncode.encode_cons
#print axioms JsProof.Test262.UriEncode.NoPair
#print axioms JsProof.Test262.UriEncode.lone
#print axioms JsProof.Test262.UriEncode.no_pair
#print axioms JsProof.Test262.UriEncode.no_pair_iff
#print axioms JsProof.Test262.UriEncode.unit_point
#print axioms JsProof.Test262.UriEncode.full_point
#print axioms JsProof.Test262.UriEncode.restricted
#print axioms JsProof.Test262.UriEncode.Encodes
#print axioms JsProof.Test262.UriEncode.one
#print axioms JsProof.Test262.UriEncode.joined
#print axioms JsProof.Test262.UriEncode.unpaired
#print axioms JsProof.Test262.UriEncode.Encodes.output
#print axioms JsProof.Test262.UriEncode.Encodes.valid
#print axioms JsProof.Test262.UriEncode.Encodes.unique
#print axioms JsProof.Test262.UriEncode.cons_valid
#print axioms JsProof.Test262.UriEncode.sound
#print axioms JsProof.Test262.UriEncode.encode_iff
#print axioms JsProof.Test262.UriEncode.Unpaired
#print axioms JsProof.Test262.UriEncode.Unpaired.fails
#print axioms JsProof.Test262.UriEncode.Encodes.failure
#print axioms JsProof.Test262.UriEncode.error_iff
#print axioms JsProof.Test262.UriEncode.single_inverse
#print axioms JsProof.Test262.UriEncode.prepend_inverse
#print axioms JsProof.Test262.UriEncode.Encodes.inverse
#print axioms JsProof.Test262.UriEncode.roundtrip
#print axioms JsProof.Test262.UriEncode.injective
