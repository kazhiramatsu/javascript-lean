import TextValue

set_option backward.match.sparseCases false

namespace JsProof.Values.TextExamples

open Text

theorem empty : truth [] = false ∧ atUnit [] 0 = none ∧ codePointAt [] 0 = none ∧
    quoted '"' (bytes "\";") = some ([], bytes ";") := ⟨rfl, rfl, rfl, rfl⟩

theorem zero_unit : truth [0] = true ∧ equal [0] [] = false ∧ atUnit [0] 0 = some [0] :=
  ⟨rfl, rfl, rfl⟩

theorem pair : atUnit [0xD83D, 0xDE00] 0 = some [0xD83D] ∧
    atUnit [0xD83D, 0xDE00] 1 = some [0xDE00] ∧
    codePointAt [0xD83D, 0xDE00] 0 = some 0x1F600 ∧
    codePointAt [0xD83D, 0xDE00] 1 = some 0xDE00 ∧
    atUnit [0xD83D, 0xDE00] 2 = none ∧ codePointAt [0xD83D, 0xDE00] 2 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lone : codePointAt [0xD800] 0 = some 0xD800 ∧
    codePointAt [0xDFFF] 0 = some 0xDFFF ∧
    codePointAt [0xDC00, 0xD800] 0 = some 0xDC00 ∧
    codePointAt [0xDBFF, 0xD800] 0 = some 0xDBFF ∧
    codePointAt [0xDBFF, 0xE000] 0 = some 0xDBFF := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem limits : codePointAt [0xD800, 0xDC00] 0 = some 0x10000 ∧
    codePointAt [0xDBFF, 0xDFFF] 0 = some 0x10FFFF ∧
    encode 0xFFFF = [0xFFFF] ∧ encode 0x10000 = [0xD800, 0xDC00] ∧
    encode 0x10FFFF = [0xDBFF, 0xDFFF] := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem valid_limits : Valid [0xFFFF] ∧ Valid [0xD800] ∧ ¬Valid [0x10000] :=
  ⟨valid_singleton.mpr (by decide), valid_singleton.mpr (by decide),
    fun h => Nat.lt_irrefl _ (valid_singleton.mp h)⟩

theorem no_normalization : equal [0xE9] [0x65, 0x301] = false := rfl

theorem raw_unicode : quoted '\'' (bytes "é日😀' + y") =
    some ([0xE9, 0x65E5, 0xD83D, 0xDE00], bytes " + y") := rfl

theorem escaped_unicode : quoted '"' (bytes "\\uD83D\\ude00\\uD800\\u{DFFF}\"x") =
    some ([0xD83D, 0xDE00, 0xD800, 0xDFFF], bytes "x") := rfl

theorem escaped_scalar : quoted '\'' (bytes "\\u{00000001F600}\\u{10FFFF}'") =
    some ([0xD83D, 0xDE00, 0xDBFF, 0xDFFF], []) := rfl

theorem escapes : quoted '"' (bytes "\\0\\x41\\r\\t\\b\\v\\f\\n\\q\"!") =
    some ([0, 65, 13, 9, 8, 11, 12, 10, 113], bytes "!") := rfl

theorem delimiters : quoted '\'' (bytes "\\'\\u0027\\\\'tail") =
    some ([39, 39, 92], bytes "tail") ∧
    quoted '"' (bytes "'\\\"\\x22\"tail") = some ([39, 34, 34], bytes "tail") := ⟨rfl, rfl⟩

theorem continuation : quoted '"' (bytes "a\\\r\nb\\\nc\\\rd\"") =
    some ([97, 98, 99, 100], []) := rfl

theorem separators : quoted '"' (bytes "\u2028\\\u2029\"") = some ([0x2028], []) := rfl

theorem invalid_delimiters : quoted 'x' (bytes "x") = none ∧
    quoted '"' (bytes "x'") = none ∧ quoted '\'' (bytes "\n'") = none ∧
    quoted '"' (bytes "\\") = none := ⟨rfl, rfl, rfl, rfl⟩

theorem invalid_escapes : quoted '"' (bytes "\\0" ++ bytes "7\"") = none ∧
    quoted '"' (bytes "\\8\"") = none ∧ quoted '"' (bytes "\\x1\"") = none ∧
    quoted '"' (bytes "\\u1z12\"") = none ∧ quoted '"' (bytes "\\u{}\"") = none ∧
    quoted '"' (bytes "\\u{110000}\"") = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Direct byte lists also let us test data which JsProof.bytes cannot produce.
private def malformed (rawBytes : List Nat) :=
  quoted '"' (rawBytes.map Char.ofNat ++ ['"'])

theorem invalid_utf8 : malformed [0x80] = none ∧ malformed [0xC0, 0x80] = none ∧
    malformed [0xE0, 0x80, 0x80] = none ∧ malformed [0xED, 0xA0, 0x80] = none ∧
    malformed [0xF4, 0x90, 0x80, 0x80] = none ∧ malformed [0xF0, 0x90] = none ∧
    malformed [0x100] = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end JsProof.Values.TextExamples

#print axioms JsProof.Values.Text.Valid
#print axioms JsProof.Values.Text.Representable
#print axioms JsProof.Values.Text.truth
#print axioms JsProof.Values.Text.equal
#print axioms JsProof.Values.Text.unitAt
#print axioms JsProof.Values.Text.atUnit
#print axioms JsProof.Values.Text.SurrogatePair
#print axioms JsProof.Values.Text.pairPoint
#print axioms JsProof.Values.Text.codePointAt
#print axioms JsProof.Values.Text.encode
#print axioms JsProof.Values.Text.valid_append
#print axioms JsProof.Values.Text.valid_singleton
#print axioms JsProof.Values.Text.truth_iff
#print axioms JsProof.Values.Text.false_iff
#print axioms JsProof.Values.Text.equal_iff
#print axioms JsProof.Values.Text.unequal_iff
#print axioms JsProof.Values.Text.unitAt_get
#print axioms JsProof.Values.Text.unitAt_none
#print axioms JsProof.Values.Text.unitAt_valid
#print axioms JsProof.Values.Text.atUnit_iff
#print axioms JsProof.Values.Text.atUnit_get
#print axioms JsProof.Values.Text.atUnit_none
#print axioms JsProof.Values.Text.atUnit_valid
#print axioms JsProof.Values.Text.codePointAt_none
#print axioms JsProof.Values.Text.PointAt
#print axioms JsProof.Values.Text.codePointAt_iff
#print axioms JsProof.Values.Text.codePointAt_pair
#print axioms JsProof.Values.Text.codePointAt_unit
#print axioms JsProof.Values.Text.pairPoint_range
#print axioms JsProof.Values.Text.codePointAt_bound
#print axioms JsProof.Values.Text.encoded_pair
#print axioms JsProof.Values.Text.encode_valid
#print axioms JsProof.Values.Text.codePointAt_encode
#print axioms JsProof.Values.Text.atUnit_some
#print axioms JsProof.Values.Text.atUnit_truth
#print axioms JsProof.Values.Text.truth_length
#print axioms JsProof.Values.Text.equal_units
#print axioms JsProof.Values.Text.chunk
#print axioms JsProof.Values.Text.quoted
#print axioms JsProof.Values.Text.Characters
#print axioms JsProof.Values.Text.chunk_valid
#print axioms JsProof.Values.Text.quoted_iff
#print axioms JsProof.Values.Text.quoted_valid
#print axioms JsProof.Values.Text.quoted_source
#print axioms JsProof.Values.Text.quoted_shorter
#print axioms JsProof.Values.Text.quoted_representable
#print axioms JsProof.Values.Text.quoted_unique
#print axioms JsProof.Values.TextExamples.empty
#print axioms JsProof.Values.TextExamples.zero_unit
#print axioms JsProof.Values.TextExamples.pair
#print axioms JsProof.Values.TextExamples.lone
#print axioms JsProof.Values.TextExamples.limits
#print axioms JsProof.Values.TextExamples.valid_limits
#print axioms JsProof.Values.TextExamples.no_normalization
#print axioms JsProof.Values.TextExamples.raw_unicode
#print axioms JsProof.Values.TextExamples.escaped_unicode
#print axioms JsProof.Values.TextExamples.escaped_scalar
#print axioms JsProof.Values.TextExamples.escapes
#print axioms JsProof.Values.TextExamples.delimiters
#print axioms JsProof.Values.TextExamples.continuation
#print axioms JsProof.Values.TextExamples.separators
#print axioms JsProof.Values.TextExamples.invalid_delimiters
#print axioms JsProof.Values.TextExamples.invalid_escapes
#print axioms JsProof.Values.TextExamples.invalid_utf8
