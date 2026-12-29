import Test262UriCodec
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriCodec.Tests

open JsProof.Values

example : decode .component [37] = some .uriError := by kernel_rfl
example : decode .component [37,65] = some .uriError := by kernel_rfl
example : decode .component [37,113,48] = some .uriError := by kernel_rfl
example : decode .component [37,102,103] = some .uriError := by kernel_rfl
example : decode .component [37,48,48] = some (.normal [0]) := by kernel_rfl
example : decode .component [37,50,66] = some (.normal [43]) := by kernel_rfl
example : decode .component [37,50,102] = some (.normal [47]) := by kernel_rfl
example : decode .uri [37,50,102] = some (.normal [37,50,102]) := by kernel_rfl
example : decode .uri [37,50,51] = some (.normal [37,50,51]) := by kernel_rfl
example : decode .component [37,50,53,37,51,50,37,51,48] = some (.normal [37,50,48]) := by kernel_rfl
example : decode .component [37,67,48,37,56,48] = some .uriError := by kernel_rfl
example : decode .component [37,67,49,37,98,102] = some .uriError := by kernel_rfl
example : decode .component [37,67,50,37,56,48] = some (.normal [128]) := by kernel_rfl
example : decode .component [37,100,102,37,66,70] = some (.normal [2047]) := by kernel_rfl
example : decode .component [37,68,70,37,102,102] = some .uriError := by kernel_rfl
example : decode .component [37,69,48,37,57,70,37,66,70] = some .uriError := by kernel_rfl
example : decode .component [37,69,48,37,65,48,37,56,48] = some (.normal [2048]) := by kernel_rfl
example : decode .component [37,69,68,37,57,102,37,98,102] = some (.normal [55295]) := by kernel_rfl
example : decode .component [37,69,68,37,65,48,37,56,48] = some .uriError := by kernel_rfl
example : decode .component [37,69,68,37,66,70,37,66,70] = some .uriError := by kernel_rfl
example : decode .component [37,69,69,37,56,48,37,56,48] = some (.normal [57344]) := by kernel_rfl
example : decode .component [37,69,102,37,98,70,37,98,70] = some (.normal [65535]) := by kernel_rfl
example : decode .component [37,70,48,37,56,70,37,66,70,37,66,70] = some .uriError := by kernel_rfl
example : decode .component [37,70,48,37,57,48,37,56,48,37,56,48] = some (.normal [55296,56320]) := by kernel_rfl
example : decode .component [37,70,48,37,57,70,37,57,56,37,56,48] = some (.normal [55357,56832]) := by kernel_rfl
example : decode .component [37,70,52,37,56,70,37,66,70,37,66,70] = some (.normal [56319,57343]) := by kernel_rfl
example : decode .component [37,70,52,37,57,48,37,56,48,37,56,48] = some .uriError := by kernel_rfl
example : decode .component [37,70,53,37,56,48,37,56,48,37,56,48] = some .uriError := by kernel_rfl
example : decode .component [37,70,56,37,65,48,37,65,48,37,65,48] = some .uriError := by kernel_rfl
example : decode .uri [97,37,101,102,37,98,70,37,98,70,98,99,37,102,102] = some .uriError := by kernel_rfl

example : scan .uri 0 [37] = none := by kernel_rfl
example : decode .uri [37] = some .uriError := by kernel_rfl
example : decode .uri [55296] = some (.normal [55296]) := by kernel_rfl
example : decode .component [56320] = some (.normal [56320]) := by kernel_rfl
example : decode .component [37,70,48,37,65,48] = some .uriError := by kernel_rfl


end JsProof.Test262.UriCodec.Tests

#print axioms JsProof.Test262.UriCodec.Mode
#print axioms JsProof.Test262.UriCodec.reserved
#print axioms JsProof.Test262.UriCodec.preserve
#print axioms JsProof.Test262.UriCodec.hex
#print axioms JsProof.Test262.UriCodec.escape
#print axioms JsProof.Test262.UriCodec.octet
#print axioms JsProof.Test262.UriCodec.octet_iff
#print axioms JsProof.Test262.UriCodec.missing
#print axioms JsProof.Test262.UriCodec.digit_lt
#print axioms JsProof.Test262.UriCodec.octet_lt
#print axioms JsProof.Test262.UriCodec.hex_iff
#print axioms JsProof.Test262.UriCodec.octet_escape
#print axioms JsProof.Test262.UriCodec.pull
#print axioms JsProof.Test262.UriCodec.Pull
#print axioms JsProof.Test262.UriCodec.Pull.eval
#print axioms JsProof.Test262.UriCodec.pull_iff
#print axioms JsProof.Test262.UriCodec.Pull.width
#print axioms JsProof.Test262.UriCodec.Pull.suffix
#print axioms JsProof.Test262.UriCodec.pull_progress
#print axioms JsProof.Test262.UriCodec.pull_reject
#print axioms JsProof.Test262.UriCodec.pull_invalid
#print axioms JsProof.Test262.UriCodec.pull_next
#print axioms JsProof.Test262.UriCodec.Lead
#print axioms JsProof.Test262.UriCodec.lead
#print axioms JsProof.Test262.UriCodec.Starts
#print axioms JsProof.Test262.UriCodec.lead_iff
#print axioms JsProof.Test262.UriCodec.Valid
#print axioms JsProof.Test262.UriCodec.emit
#print axioms JsProof.Test262.UriCodec.emit_iff
#print axioms JsProof.Test262.UriCodec.single
#print axioms JsProof.Test262.UriCodec.expand
#print axioms JsProof.Test262.UriCodec.escaped
#print axioms JsProof.Test262.UriCodec.escaped_hit
#print axioms JsProof.Test262.UriCodec.escaped_bad
#print axioms JsProof.Test262.UriCodec.expand_more
#print axioms JsProof.Test262.UriCodec.escaped_invalid
#print axioms JsProof.Test262.UriCodec.emit_bad
#print axioms JsProof.Test262.UriCodec.emit_illegal
#print axioms JsProof.Test262.UriCodec.Escapes
#print axioms JsProof.Test262.UriCodec.Malformed
#print axioms JsProof.Test262.UriCodec.Escapes.value
#print axioms JsProof.Test262.UriCodec.Malformed.reject
#print axioms JsProof.Test262.UriCodec.classified
#print axioms JsProof.Test262.UriCodec.escaped_iff
#print axioms JsProof.Test262.UriCodec.malformed_iff
#print axioms JsProof.Test262.UriCodec.Escapes.progress
#print axioms JsProof.Test262.UriCodec.Escapes.supplementary
#print axioms JsProof.Test262.UriCodec.Result
#print axioms JsProof.Test262.UriCodec.prepend
#print axioms JsProof.Test262.UriCodec.scan
#print axioms JsProof.Test262.UriCodec.Decodes
#print axioms JsProof.Test262.UriCodec.Decodes.bounded
#print axioms JsProof.Test262.UriCodec.Decodes.unique
#print axioms JsProof.Test262.UriCodec.exists_result
#print axioms JsProof.Test262.UriCodec.decode
#print axioms JsProof.Test262.UriCodec.total
#print axioms JsProof.Test262.UriCodec.decode_iff
#print axioms JsProof.Test262.UriCodec.Decodes.raw
#print axioms JsProof.Test262.UriCodec.Escapes.change
#print axioms JsProof.Test262.UriCodec.prepend_error
#print axioms JsProof.Test262.UriCodec.Decodes.error_change
#print axioms JsProof.Test262.UriCodec.error_iff
#print axioms JsProof.Test262.UriCodec.raw
#print axioms JsProof.Test262.UriCodec.bad_tail
#print axioms JsProof.Test262.UriCodec.byte
#print axioms JsProof.Test262.UriCodec.component
#print axioms JsProof.Test262.UriCodec.kept
