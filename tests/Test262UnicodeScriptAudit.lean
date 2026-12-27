import Test262UnicodeScript
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.Unicode.Read.Controls

-- Only these small examples are ASCII. The production adapter checks
-- String.ofList against the complete body, including literal Unicode.
def probe (s : String) :=
  match program (JsProof.bytes s) with
  | none => false
  | some cs => accepted cs

theorem letter : probe "var \\u{10400} = 4; assert.sameValue(\\u{10400}, 4);" = true := by kernel_rfl
theorem digitTail : probe "var $\\u0030 = 12; // decimal suffix\nassert.sameValue($0, 12);" = true := by kernel_rfl
theorem invalidDigit : probe "var \\u0030;" = false := by kernel_rfl
theorem invalidStart : probe "var \\u200d;" = false := by kernel_rfl
theorem emptyEscape : probe "var \\u{};" = false := by kernel_rfl
theorem tooLarge : probe "var \\u{110000};" = false := by kernel_rfl
theorem surrogate : probe "var \\uD800;" = false := by kernel_rfl
theorem extra : probe "var x = 1; assert.sameValue(x, 1); x++;" = false := by kernel_rfl
theorem different : probe "var x = 2; assert.sameValue(\\u0078, 1);" = false := by kernel_rfl
theorem reserved : probe "var \\u0069f = 1;" = false := by kernel_rfl
theorem duplicate : probe "var \\u{61}; var a;" = false := by kernel_rfl
theorem latinKeyword : probe "var l\\u0065t = 1;" = false := by kernel_rfl
theorem skippedThrow : probe "var x = 1; if (x !== 1) { throw new Test262Error('#x'); }" = true :=
  by kernel_rfl
theorem invalidThrow : probe "var x = 1; if (x !== 1) { throw\nnew Test262Error('#x'); }" = false :=
  by kernel_rfl
theorem unbound : probe "var x; assert.sameValue(y, 1);" = false := by kernel_rfl

end JsProof.Test262.Unicode.Read.Controls

#print axioms JsProof.Test262.Unicode.Read.hex
#print axioms JsProof.Test262.Unicode.Read.hexDigits
#print axioms JsProof.Test262.Unicode.Read.escape
#print axioms JsProof.Test262.Unicode.Read.next
#print axioms JsProof.Test262.Unicode.Read.admissible
#print axioms JsProof.Test262.Unicode.Read.more
#print axioms JsProof.Test262.Unicode.Read.allowed
#print axioms JsProof.Test262.Unicode.Read.binding
#print axioms JsProof.Test262.Unicode.Read.decoded
#print axioms JsProof.Test262.Unicode.Read.legal
#print axioms JsProof.Test262.Unicode.Read.Command
#print axioms JsProof.Test262.Unicode.Read.trim
#print axioms JsProof.Test262.Unicode.Read.consume
#print axioms JsProof.Test262.Unicode.Read.integer
#print axioms JsProof.Test262.Unicode.Read.variableItem
#print axioms JsProof.Test262.Unicode.Read.assertion
#print axioms JsProof.Test262.Unicode.Read.comparison
#print axioms JsProof.Test262.Unicode.Read.readOne
#print axioms JsProof.Test262.Unicode.Read.collect
#print axioms JsProof.Test262.Unicode.Read.program
#print axioms JsProof.Test262.Unicode.Read.declared
#print axioms JsProof.Test262.Unicode.Read.value
#print axioms JsProof.Test262.Unicode.Read.lookup
#print axioms JsProof.Test262.Unicode.Read.observed
#print axioms JsProof.Test262.Unicode.Read.execute
#print axioms JsProof.Test262.Unicode.Read.apart
#print axioms JsProof.Test262.Unicode.Read.apart_sound
#print axioms JsProof.Test262.Unicode.Read.unique
#print axioms JsProof.Test262.Unicode.Read.nodup
#print axioms JsProof.Test262.Unicode.Read.Trace
#print axioms JsProof.Test262.Unicode.Read.put
#print axioms JsProof.Test262.Unicode.Read.compare
#print axioms JsProof.Test262.Unicode.Read.simulate
#print axioms JsProof.Test262.Unicode.Read.accepted
#print axioms JsProof.Test262.Unicode.Read.Outcome
#print axioms JsProof.Test262.Unicode.Read.sound
#print axioms JsProof.Test262.Unicode.Read.Derivation
#print axioms JsProof.Test262.Unicode.Read.Pass
#print axioms JsProof.Test262.Unicode.Read.pass
#print axioms JsProof.Test262.Unicode.Read.Controls.letter
#print axioms JsProof.Test262.Unicode.Read.Controls.digitTail
#print axioms JsProof.Test262.Unicode.Read.Controls.invalidDigit
#print axioms JsProof.Test262.Unicode.Read.Controls.invalidStart
#print axioms JsProof.Test262.Unicode.Read.Controls.emptyEscape
#print axioms JsProof.Test262.Unicode.Read.Controls.tooLarge
#print axioms JsProof.Test262.Unicode.Read.Controls.surrogate
#print axioms JsProof.Test262.Unicode.Read.Controls.extra
#print axioms JsProof.Test262.Unicode.Read.Controls.different
#print axioms JsProof.Test262.Unicode.Read.Controls.reserved
#print axioms JsProof.Test262.Unicode.Read.Controls.duplicate
#print axioms JsProof.Test262.Unicode.Read.Controls.latinKeyword
#print axioms JsProof.Test262.Unicode.Read.Controls.skippedThrow
#print axioms JsProof.Test262.Unicode.Read.Controls.invalidThrow
#print axioms JsProof.Test262.Unicode.Read.Controls.unbound
