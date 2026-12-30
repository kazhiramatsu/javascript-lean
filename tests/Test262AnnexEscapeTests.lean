import Test262AnnexEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexEscape.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : unescape [37,117,68,56,48,48] = [55296] := by kernel_rfl
example : escape [55296,120,56320] = [37,117,68,56,48,48,120,37,117,68,67,48,48] := by kernel_rfl
example : unescape [37,117,37,52,51] = [37,117,67] := by kernel_rfl
example : escape (unescape [37,52,49]) ≠ [37,52,49] := by decide

example : inspect "assert.sameValue(escape('\\udffe\\x80x'), '%uDFFE%80x');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(escape('\\u{1F648}'), '%uD83D%uDE48', 'two code units');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(escape('\\udffe'), '%udffe');\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape('%uDFFE%80x'), '\\udffe\\x80x');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%udffe%80x'), '\\udffe\\x80x');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%U00bF%uF'), '%U00bF%uF');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%U00bF'), '\\xBF');\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape('%%%ux%aF%u000%!'), '%%%ux\\xaf%u000%!');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%g%4a'), '%gJ');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%u0%41a'), '%u0Aa');\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape('%u0%41a'), '%u0%41a');\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape('%u00%'), '%u00%');\n;" = none := by kernel_rfl
example : inspect "var passthrough='x_@*+57';assert.sameValue(escape(passthrough),passthrough);" = some true := by kernel_rfl
example : inspect "var passthrough='A%';assert.sameValue(escape(passthrough),passthrough);" = some false := by kernel_rfl
example : inspect "" = none := by kernel_rfl
example : inspect "assert.sameValue(escape('$'), '%24');\nassert.sameValue(escape('-'), '%2d');\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(escape('ug'), 'ug');\nassert.sameValue(unescape('ug'), 'ug');\n" = none := by kernel_rfl

end JsProof.Test262.AnnexEscape.Tests

#print axioms JsProof.Test262.AnnexEscape.plain
#print axioms JsProof.Test262.AnnexEscape.digits
#print axioms JsProof.Test262.AnnexEscape.emit
#print axioms JsProof.Test262.AnnexEscape.escape
#print axioms JsProof.Test262.AnnexEscape.four
#print axioms JsProof.Test262.AnnexEscape.four_iff
#print axioms JsProof.Test262.AnnexEscape.four_lt
#print axioms JsProof.Test262.AnnexEscape.four_hex
#print axioms JsProof.Test262.AnnexEscape.tail4
#print axioms JsProof.Test262.AnnexEscape.tail2
#print axioms JsProof.Test262.AnnexEscape.marker
#print axioms JsProof.Test262.AnnexEscape.short_u
#print axioms JsProof.Test262.AnnexEscape.step
#print axioms JsProof.Test262.AnnexEscape.copied
#print axioms JsProof.Test262.AnnexEscape.malformed
#print axioms JsProof.Test262.AnnexEscape.short
#print axioms JsProof.Test262.AnnexEscape.long
#print axioms JsProof.Test262.AnnexEscape.Piece
#print axioms JsProof.Test262.AnnexEscape.piece
#print axioms JsProof.Test262.AnnexEscape.Piece.step_eq
#print axioms JsProof.Test262.AnnexEscape.Reads
#print axioms JsProof.Test262.AnnexEscape.reads_iff
#print axioms JsProof.Test262.AnnexEscape.Reads.smaller
#print axioms JsProof.Test262.AnnexEscape.validTail
#print axioms JsProof.Test262.AnnexEscape.Reads.valid
#print axioms JsProof.Test262.AnnexEscape.walk
#print axioms JsProof.Test262.AnnexEscape.unescape
#print axioms JsProof.Test262.AnnexEscape.Decodes
#print axioms JsProof.Test262.AnnexEscape.enough
#print axioms JsProof.Test262.AnnexEscape.Decodes.run
#print axioms JsProof.Test262.AnnexEscape.unescape_iff
#print axioms JsProof.Test262.AnnexEscape.Decodes.valid
#print axioms JsProof.Test262.AnnexEscape.Decodes.bounded
#print axioms JsProof.Test262.AnnexEscape.Encodes
#print axioms JsProof.Test262.AnnexEscape.Encodes.run
#print axioms JsProof.Test262.AnnexEscape.encodes
#print axioms JsProof.Test262.AnnexEscape.escape_iff
#print axioms JsProof.Test262.AnnexEscape.Encodes.inverse
#print axioms JsProof.Test262.AnnexEscape.roundtrip
#print axioms JsProof.Test262.AnnexEscape.injective
#print axioms JsProof.Test262.AnnexEscape.Encodes.bounded
#print axioms JsProof.Test262.AnnexEscape.Ascii
#print axioms JsProof.Test262.AnnexEscape.plain_lt
#print axioms JsProof.Test262.AnnexEscape.hex_lt
#print axioms JsProof.Test262.AnnexEscape.Ascii.cons
#print axioms JsProof.Test262.AnnexEscape.Ascii.pair
#print axioms JsProof.Test262.AnnexEscape.Encodes.ascii
#print axioms JsProof.Test262.AnnexEscape.ascii_escaped
#print axioms JsProof.Test262.AnnexEscape.valid_escaped
#print axioms JsProof.Test262.AnnexEscape.valid_unescaped
#print axioms JsProof.Test262.AnnexEscape.Native
#print axioms JsProof.Test262.AnnexEscape.Native.name
#print axioms JsProof.Test262.AnnexEscape.Native.apply
#print axioms JsProof.Test262.AnnexEscape.Native.Rel
#print axioms JsProof.Test262.AnnexEscape.Native.iff
#print axioms JsProof.Test262.AnnexEscape.binding
#print axioms JsProof.Test262.AnnexEscape.global
#print axioms JsProof.Test262.AnnexEscape.initial
#print axioms JsProof.Test262.AnnexEscape.deny
#print axioms JsProof.Test262.AnnexEscape.Signature
#print axioms JsProof.Test262.AnnexEscape.signature
#print axioms JsProof.Test262.AnnexEscape.Converted
#print axioms JsProof.Test262.AnnexEscape.converted
#print axioms JsProof.Test262.AnnexEscape.check
#print axioms JsProof.Test262.AnnexEscape.Call
#print axioms JsProof.Test262.AnnexEscape.check_iff
#print axioms JsProof.Test262.AnnexEscape.Call.deterministic
#print axioms JsProof.Test262.AnnexEscape.Sample
#print axioms JsProof.Test262.AnnexEscape.Program
#print axioms JsProof.Test262.AnnexEscape.lex
#print axioms JsProof.Test262.AnnexEscape.sample
#print axioms JsProof.Test262.AnnexEscape.rows
#print axioms JsProof.Test262.AnnexEscape.literal
#print axioms JsProof.Test262.AnnexEscape.fixed
#print axioms JsProof.Test262.AnnexEscape.parse
#print axioms JsProof.Test262.AnnexEscape.Sample.ok
#print axioms JsProof.Test262.AnnexEscape.All
#print axioms JsProof.Test262.AnnexEscape.all_iff
#print axioms JsProof.Test262.AnnexEscape.All.each
#print axioms JsProof.Test262.AnnexEscape.unchanged
#print axioms JsProof.Test262.AnnexEscape.variableKey
#print axioms JsProof.Test262.AnnexEscape.reserved
#print axioms JsProof.Test262.AnnexEscape.posted
#print axioms JsProof.Test262.AnnexEscape.Fixed
#print axioms JsProof.Test262.AnnexEscape.fixed_iff
#print axioms JsProof.Test262.AnnexEscape.approved
#print axioms JsProof.Test262.AnnexEscape.Effects
#print axioms JsProof.Test262.AnnexEscape.approved_iff
#print axioms JsProof.Test262.AnnexEscape.Pass
#print axioms JsProof.Test262.AnnexEscape.verified
#print axioms JsProof.Test262.AnnexEscape.Pass.replay
