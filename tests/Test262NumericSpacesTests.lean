import Test262NumericSpaces
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericSpaces.Tests

open JsProof.Values

def source (s : String) := ((lex s).toOption.bind parse).map approved

example : source "var n; var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){if (parseFloat(uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}if (parseFloat(uspU[index]+uspU[index]+uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}n=parseFloat(uspU[index]); if(!(n!==n)){throw new Test262Error('bad'+uspS[index]+'!');}}" = some true := by kernel_rfl
example : source " var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){assert.sameValue(parseInt(uspU[index]+\"8\"),parseInt(\"8\"));assert.sameValue(parseInt(uspU[index]+uspU[index]+uspU[index]+\"8\"),parseInt(\"8\"));let n=parseInt(uspU[index]); assert(n!==n);}" = some true := by kernel_rfl
example : source "var mongolianVowelSeparator=\"\\u180E\";\nassert.sameValue(parseFloat(mongolianVowelSeparator+\"2.4\"),NaN);assert.sameValue(parseFloat(mongolianVowelSeparator+mongolianVowelSeparator+mongolianVowelSeparator+\"2.4\"),NaN);assert.sameValue(parseFloat(mongolianVowelSeparator),NaN);" = some true := by kernel_rfl
example : source "for(var i=2;i<=36;i++){assert.sameValue(parseInt(\"?\",i),NaN);}" = some true := by kernel_rfl
example : source "var n; var uspU=['\\u2001','\\u180e']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){if (parseFloat(uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}if (parseFloat(uspU[index]+uspU[index]+uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}n=parseFloat(uspU[index]); if(!(n!==n)){throw new Test262Error('bad'+uspS[index]+'!');}}" = some false := by kernel_rfl
example : source " var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index\n++){assert.sameValue(parseInt(uspU[index]+\"8\"),parseInt(\"8\"));assert.sameValue(parseInt(uspU[index]+uspU[index]+uspU[index]+\"8\"),parseInt(\"8\"));let n=parseInt(uspU[index]); assert(n!==n);}" = none := by kernel_rfl
example : source "var n; var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){if (parseFloat(uspU[index]+\"3\") !== parseFloat(\"3\")) {throw \rnew Test262Error('bad'+uspS[index]+'!');}if (parseFloat(uspU[index]+uspU[index]+uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}n=parseFloat(uspU[index]); if(!(n!==n)){throw new Test262Error('bad'+uspS[index]+'!');}}" = none := by kernel_rfl
example : source "var n; var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){if (parseFloat(uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[0]+'!');}if (parseFloat(uspU[index]+uspU[index]+uspU[index]+\"3\") !== parseFloat(\"3\")) {throw new Test262Error('bad'+uspS[index]+'!');}n=parseFloat(uspU[index]); if(!(n!==n)){throw new Test262Error('bad'+uspS[index]+'!');}}" = none := by kernel_rfl
example : source " var uspU=['\\u2001','\\u205f']; var uspS=[\"A\",\"B\"];for (var index=0;index<uspU.length;index++){assert.sameValue(parseInt(uspU[index]+\"8\"),parseInt(\"8\"));assert.sameValue(parseInt(uspU[index]+uspU[index]+uspU[index]+\"8\"),parseInt(\"8\"));var n=parseInt(uspU[index]); assert(n!==n);}" = none := by kernel_rfl
example : source "var mongolianVowelSeparator=\"\\u2001\";\nassert.sameValue(parseFloat(mongolianVowelSeparator+\"2.4\"),NaN);assert.sameValue(parseFloat(mongolianVowelSeparator+mongolianVowelSeparator+mongolianVowelSeparator+\"2.4\"),NaN);assert.sameValue(parseFloat(mongolianVowelSeparator),NaN);" = some false := by kernel_rfl
example : source "for(var i=2;i<=36;i++){assert.sameValue(parseInt(\"3\",i),NaN);}" = some false := by kernel_rfl
example : source "for(var i=2;i<=35;i++){assert.sameValue(parseInt(\"?\",i),NaN);}" = none := by kernel_rfl
example : source "for(var i=2;i<=36;i++){assert.sameValue(parseInt(\"?\",i),NaN);}i++" = none := by kernel_rfl

example : (Number.negZero.strictEqual .negZero) = true := by kernel_rfl
example : ((Number.nan.strictEqual .nan)) = false := by kernel_rfl
example : NumericText.space 0x180E = false := by kernel_rfl
example : NumericText.space 0x202F = true := by kernel_rfl
example : checks (fun i => decide (i ≠ 36)) 2 35 = false := by kernel_rfl
example : checks (fun i => decide (i ≠ 37)) 2 35 = true := by kernel_rfl

end JsProof.Test262.NumericSpaces.Tests

#print axioms JsProof.Test262.NumericSpaces.checks
#print axioms JsProof.Test262.NumericSpaces.checks_iff
#print axioms JsProof.Test262.NumericSpaces.Steps
#print axioms JsProof.Test262.NumericSpaces.Steps.bounds
#print axioms JsProof.Test262.NumericSpaces.Steps.complete
#print axioms JsProof.Test262.NumericSpaces.sequence
#print axioms JsProof.Test262.NumericSpaces.inclusive_test
#print axioms JsProof.Test262.NumericSpaces.Op
#print axioms JsProof.Test262.NumericSpaces.call
#print axioms JsProof.Test262.NumericSpaces.compared
#print axioms JsProof.Test262.NumericSpaces.test
#print axioms JsProof.Test262.NumericSpaces.Compared
#print axioms JsProof.Test262.NumericSpaces.compared_iff
#print axioms JsProof.Test262.NumericSpaces.self
#print axioms JsProof.Test262.NumericSpaces.unequal_self
#print axioms JsProof.Test262.NumericSpaces.self_iff
#print axioms JsProof.Test262.NumericSpaces.triple
#print axioms JsProof.Test262.NumericSpaces.entry
#print axioms JsProof.Test262.NumericSpaces.selected
#print axioms JsProof.Test262.NumericSpaces.row
#print axioms JsProof.Test262.NumericSpaces.Row
#print axioms JsProof.Test262.NumericSpaces.row_iff
#print axioms JsProof.Test262.NumericSpaces.Row.terminal
#print axioms JsProof.Test262.NumericSpaces.Program
#print axioms JsProof.Test262.NumericSpaces.sep
#print axioms JsProof.Test262.NumericSpaces.base
#print axioms JsProof.Test262.NumericSpaces.base_iff
#print axioms JsProof.Test262.NumericSpaces.approved
#print axioms JsProof.Test262.NumericSpaces.Exit
#print axioms JsProof.Test262.NumericSpaces.finish
#print axioms JsProof.Test262.NumericSpaces.Executes
#print axioms JsProof.Test262.NumericSpaces.unit_sequence
#print axioms JsProof.Test262.NumericSpaces.radix_sequence
#print axioms JsProof.Test262.NumericSpaces.executes_iff
#print axioms JsProof.Test262.NumericSpaces.all_radices
#print axioms JsProof.Test262.NumericSpaces.Read.Words
#print axioms JsProof.Test262.NumericSpaces.Read.Parser
#print axioms JsProof.Test262.NumericSpaces.Read.scan
#print axioms JsProof.Test262.NumericSpaces.Read.literal
#print axioms JsProof.Test262.NumericSpaces.Read.strings
#print axioms JsProof.Test262.NumericSpaces.Read.table
#print axioms JsProof.Test262.NumericSpaces.Read.post
#print axioms JsProof.Test262.NumericSpaces.Read.loop
#print axioms JsProof.Test262.NumericSpaces.Read.same
#print axioms JsProof.Test262.NumericSpaces.lex
#print axioms JsProof.Test262.NumericSpaces.Read.index
#print axioms JsProof.Test262.NumericSpaces.Read.failure
#print axioms JsProof.Test262.NumericSpaces.Read.leads
#print axioms JsProof.Test262.NumericSpaces.Read.thrice
#print axioms JsProof.Test262.NumericSpaces.Read.check
#print axioms JsProof.Test262.NumericSpaces.Read.last
#print axioms JsProof.Test262.NumericSpaces.Read.units
#print axioms JsProof.Test262.NumericSpaces.Read.endSep
#print axioms JsProof.Test262.NumericSpaces.Read.separator
#print axioms JsProof.Test262.NumericSpaces.Read.vowel
#print axioms JsProof.Test262.NumericSpaces.Read.radix
#print axioms JsProof.Test262.NumericSpaces.parse
#print axioms JsProof.Test262.NumericSpaces.Pass
#print axioms JsProof.Test262.NumericSpaces.verified
#print axioms JsProof.Test262.NumericSpaces.Pass.replay
#print axioms JsProof.Test262.NumericSpaces.Pass.outcome
