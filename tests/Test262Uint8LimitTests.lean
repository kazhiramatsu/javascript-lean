import Test262Uint8Limit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Limit.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open BufferSlots.Read (ascii)
def read (src : String) : Option Program := (lex src).toOption.bind parse
def testSource (src : String) := (read src).map approved
def modes := [ascii "loose",ascii "strict",ascii "stop-before-partial"]
def short : Table := ⟨[ascii "!",ascii "AQID!"],modes⟩
def bad : Table := ⟨[ascii "A!",ascii "AAB?"],modes⟩
def good : Table := ⟨[ascii "AQID?",ascii "AQID!"],modes⟩
def full := Program.full bad good ⟨4,3⟩ [1,2,3]
def empty := Program.empty short ⟨0,0⟩

example : read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" = some full := by kernel_rfl
example : read "var u8=new Uint8Array(0);for(var string of [\"!\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){var result=u8.setFromBase64(string,{lastChunkHandling});assert.sameValue(result.read,0,`Read for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,0,`Write for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" = some empty := by kernel_rfl
example : full.commands.length = 12 := by kernel_rfl
example : empty.commands.length = 6 := by kernel_rfl
example : Runs full := approved_iff.mp (by kernel_rfl)
example : Runs empty := approved_iff.mp (by kernel_rfl)
example : approved (.empty short ⟨1,0⟩) = false := by kernel_rfl
example : approved (.full bad good ⟨4,3⟩ [3,2,1]) = false := by kernel_rfl
example : approved (.full bad good ⟨4,2⟩ [1,2,3]) = false := by kernel_rfl
example : approved (.full bad good ⟨5,3⟩ [1,2,3]) = false := by kernel_rfl
example : approved (.full good good ⟨4,3⟩ [1,2,3]) = false := by kernel_rfl
example : approved (.full bad bad ⟨4,3⟩ [1,2,3]) = false := by kernel_rfl
example : approved (.empty ⟨[ascii "!"],[ascii "bad"]⟩ ⟨0,0⟩) = false := by kernel_rfl
example : approved (.empty ⟨[],modes⟩ ⟨0,0⟩) = false := by kernel_rfl
example : approved (.empty ⟨[ascii "Zg=="],[]⟩ ⟨0,0⟩) = false := by kernel_rfl
example : parse [] = none := by kernel_rfl

#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}x;" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x011,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0xg2,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(1);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of []){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid++}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(0);for(var string of [\"!\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){var result=u8.setFromBase64(string,{lastChunkHandling});assert.sameValue(result.read,0,`Read for \"${invalid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,0,`Write for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling:undefined});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(2);for(var string of [\"!\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){var result=u8.setFromBase64(string,{lastChunkHandling});assert.sameValue(result.read,0,`Read for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,0,`Write for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[3],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,'Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard read "var u8=new Uint8Array(3);for(var invalid in [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == none
#guard testSource "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0xaa,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == some false
#guard testSource "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,3,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == some false
#guard testSource "var u8=new Uint8Array(0);for(var string of [\"!\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){var result=u8.setFromBase64(string,{lastChunkHandling});assert.sameValue(result.read,0,`Read for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,1,`Write for \"${string}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == some false
#guard testSource "var u8=new Uint8Array(3);for(var invalid of [\"A!\",\"AAB?\"]){for(var lastChunkHandling of [\"loose\",\"other\",\"stop-before-partial\"]){assert.throws(SyntaxError,function(){u8.setFromBase64(invalid,{lastChunkHandling});},`\"${invalid}\" is rejected with lastChunkHandling=\"${lastChunkHandling}\"`);}}for(var valid of [\"AQID?\",\"AQID!\"]){for(var lastChunkHandling of [\"loose\",\"strict\",\"stop-before-partial\"]){u8.fill(0);var result=u8.setFromBase64(valid,{lastChunkHandling});assert.sameValue(result.read,4,`Read for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(result.written,3,`Write for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[0],0x01,`Index=0 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[1],0x02,`Index=1 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);assert.sameValue(u8[2],0x03,`Index=2 for \"${valid}\" with lastChunkHandling=\"${lastChunkHandling}\"`);}}" == some false

end JsProof.Test262.Uint8Limit.Tests

#print axioms JsProof.Test262.Uint8Limit.Command
#print axioms JsProof.Test262.Uint8Limit.Command.pre
#print axioms JsProof.Test262.Uint8Limit.Command.request
#print axioms JsProof.Test262.Uint8Limit.Command.claim
#print axioms JsProof.Test262.Uint8Limit.Command.post
#print axioms JsProof.Test262.Uint8Limit.Command.probe
#print axioms JsProof.Test262.Uint8Limit.Checked
#print axioms JsProof.Test262.Uint8Limit.checked_iff
#print axioms JsProof.Test262.Uint8Limit.Command.pre_length
#print axioms JsProof.Test262.Uint8Limit.observed_image
#print axioms JsProof.Test262.Uint8Limit.Transfer
#print axioms JsProof.Test262.Uint8Limit.Checked.transfer
#print axioms JsProof.Test262.Uint8Limit.Checked.length
#print axioms JsProof.Test262.Uint8Limit.zero_octets
#print axioms JsProof.Test262.Uint8Limit.Clear
#print axioms JsProof.Test262.Uint8Limit.Frame
#print axioms JsProof.Test262.Uint8Limit.frame
#print axioms JsProof.Test262.Uint8Limit.reset
#print axioms JsProof.Test262.Uint8Limit.Physical
#print axioms JsProof.Test262.Uint8Limit.Checked.physical
#print axioms JsProof.Test262.Uint8Limit.Chain
#print axioms JsProof.Test262.Uint8Limit.Execution
#print axioms JsProof.Test262.Uint8Limit.Chain.execute
#print axioms JsProof.Test262.Uint8Limit.Table
#print axioms JsProof.Test262.Uint8Limit.Table.expand
#print axioms JsProof.Test262.Uint8Limit.Table.size
#print axioms JsProof.Test262.Uint8Limit.Program
#print axioms JsProof.Test262.Uint8Limit.Program.size
#print axioms JsProof.Test262.Uint8Limit.Program.commands
#print axioms JsProof.Test262.Uint8Limit.Program.start
#print axioms JsProof.Test262.Uint8Limit.command_count
#print axioms JsProof.Test262.Uint8Limit.test
#print axioms JsProof.Test262.Uint8Limit.test_iff
#print axioms JsProof.Test262.Uint8Limit.approved
#print axioms JsProof.Test262.Uint8Limit.Runs
#print axioms JsProof.Test262.Uint8Limit.approved_iff
#print axioms JsProof.Test262.Uint8Limit.Runs.actual
#print axioms JsProof.Test262.Uint8Limit.Label
#print axioms JsProof.Test262.Uint8Limit.Label.first
#print axioms JsProof.Test262.Uint8Limit.Label.center
#print axioms JsProof.Test262.Uint8Limit.Label.literal
#print axioms JsProof.Test262.Uint8Limit.Label.args
#print axioms JsProof.Test262.Uint8Limit.Label.bounded
#print axioms JsProof.Test262.Uint8Limit.templates
#print axioms JsProof.Test262.Uint8Limit.message
#print axioms JsProof.Test262.Uint8Limit.single
#print axioms JsProof.Test262.Uint8Limit.scan
#print axioms JsProof.Test262.Uint8Limit.Scanned
#print axioms JsProof.Test262.Uint8Limit.scan_sound
#print axioms JsProof.Test262.Uint8Limit.lex
#print axioms JsProof.Test262.Uint8Limit.lexed
#print axioms JsProof.Test262.Uint8Limit.Read.forOf
#print axioms JsProof.Test262.Uint8Limit.Read.table
#print axioms JsProof.Test262.Uint8Limit.Read.applyTo
#print axioms JsProof.Test262.Uint8Limit.Read.invalid
#print axioms JsProof.Test262.Uint8Limit.Read.assertion
#print axioms JsProof.Test262.Uint8Limit.Read.report
#print axioms JsProof.Test262.Uint8Limit.Read.atIndex
#print axioms JsProof.Test262.Uint8Limit.Read.blank
#print axioms JsProof.Test262.Uint8Limit.Read.filled
#print axioms JsProof.Test262.Uint8Limit.parse
#print axioms JsProof.Test262.Uint8Limit.Pass
#print axioms JsProof.Test262.Uint8Limit.verified
#print axioms JsProof.Test262.Uint8Limit.Pass.replay
#print axioms JsProof.Test262.Uint8Limit.Pass.effects
#print axioms JsProof.Test262.Uint8Limit.Pass.executed
