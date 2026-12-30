import Test262RegExpPastEnd
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPastEnd.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpPastEnd.lexAll s | return false
  return (RegExpPastEnd.parse ts).isSome




private def admittedOffset (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return (indices ts.length (ts.map Lex.Token.kind)).isSome

private def permitted (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return RegExpPastEndScan.allowed ts

theorem power_offset : admittedOffset "2**32-2];" = true := by kernel_rfl
theorem excluded_spaced : admittedOffset "2* *32-2];" = false := by kernel_rfl
theorem excluded_wrong_power : admittedOffset "2**30];" = false := by kernel_rfl
theorem excluded_hole : admittedOffset "5,,8];" = false := by kernel_rfl
theorem no_lf : permitted "i++" = true := by kernel_rfl
theorem excluded_lf : permitted "i\n++" = false := by kernel_rfl
theorem excluded_crlf : permitted "i/*\r\n*/++" = false := by kernel_rfl

theorem excluded_receiver : assignment "R_g"
    [.word "R_y",.dot,.word "lastIndex",.gt,.word "lastIndex",.semi] = none := by kernel_rfl
theorem excluded_subject : failure "R_g"
    [.word "assert",.dot,.word "sameValue",.lp,.word "R_g",.dot,.word "exec",.lp,.word "x",
      .rp,.comma,.word "null",.comma,.text [],.sign false,.word "S",.sign false,.text [],
      .sign false,.word "lastIndex",.rp,.semi] = none := by kernel_rfl

#print axioms JsProof.Test262.RegExpPastEnd.Boundary.power_offset
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_spaced
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_wrong_power
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.no_lf
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_lf
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_crlf
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpPastEnd.Boundary.excluded_subject

end JsProof.Test262.RegExpPastEnd.Boundary
