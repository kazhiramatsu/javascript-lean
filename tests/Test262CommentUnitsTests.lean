import Test262CommentUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CommentUnits.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : scan (lineSource 0xd800) = some [] := by kernel_rfl
example : scan (blockSource 0xdfff) = some [] := by kernel_rfl
example : scan (blockSource 42) = some [] := by kernel_rfl
example : scan (lineSource 8233) = some [8233,121,121,32,61,32,45,49] := by kernel_rfl
example : scan [47,42,97,42] = none := by kernel_rfl
example : scan [47,42,42,47,49] = some [49] := by kernel_rfl
example : classified (digits 0x180e).spell = false := by kernel_rfl
example : classified (digits 0x2028).spell = true := by kernel_rfl
example : inspect "for(var indexI=0;indexI<=65535;indexI++){\ntry{var xx=0;eval('/*var ' + String.fromCharCode(indexI)+'xx = 1*/');var differs=xx!==0;}\ncatch(e){throw new Test262Error('#'+decimalToHexString(indexI)+' throws');}\nif(differs){throw new Test262Error('#'+decimalToHexString(indexI)+' differs');}}" = some true := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = some true := by kernel_rfl
example : inspect "for(var indexI=0;indexI<=65534;indexI++){\ntry{var xx=0;eval('/*var ' + String.fromCharCode(indexI)+'xx = 1*/');var differs=xx!==0;}\ncatch(e){throw new Test262Error('#'+decimalToHexString(indexI)+' throws');}\nif(differs){throw new Test262Error('#'+decimalToHexString(indexI)+' differs');}}" = some false := by kernel_rfl
example : inspect "for(var indexI=0;indexI<65536;indexI++){\ntry{var xx=0;eval('/*var ' + String.fromCharCode(indexI)+'xx = 1*/');var differs=xx!==0;}\ncatch(e){throw new Test262Error('#'+decimalToHexString(indexI)+' throws');}\nif(differs){throw new Test262Error('#'+decimalToHexString(indexI)+' differs');}}" = none := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<15;i1++){\nfor(var i2=0;i2<15;i2++){\nfor(var i3=0;i3<15;i3++){\nfor(var i4=0;i4<15;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = some false := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<15;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = none := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','a','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = some false := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='180E'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = some false := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4\n++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = none := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i2]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = none := by kernel_rfl
example : inspect "for(var indexI=0;indexI<=65535;indexI++){\ntry{var xx=0;eval('/*var ' + String.fromCharCode(indexI)+'xx = 1*/');var differs=xx!==0;}\ncatch(e){throw\nnew Test262Error('#'+decimalToHexString(indexI)+' throws');}\nif(differs){throw new Test262Error('#'+decimalToHexString(indexI)+' differs');}}" = none := by kernel_rfl
example : inspect "for(var indexI=0;indexI<=65535;indexI++){\ntry{var xx=0;eval('/*var ' + String.fromCharCode(indexI)+'xx = 2*/');var differs=xx!==0;}\ncatch(e){throw new Test262Error('#'+decimalToHexString(indexI)+' throws');}\nif(differs){throw new Test262Error('#'+decimalToHexString(indexI)+' differs');}}" = none := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = 0');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}" = none := by kernel_rfl
example : inspect "var hex=['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'];\nfor(var i1=0;i1<16;i1++){\nfor(var i2=0;i2<16;i2++){\nfor(var i3=0;i3<16;i3++){\nfor(var i4=0;i4<16;i4++){\ntry{var uu=hex[i1]+hex[i2]+hex[i3]+hex[i4];\nvar xx=String.fromCharCode('0x'+uu);\nvar LineTerminators=((uu==='000A')||(uu==='000D')||(uu==='2028')||(uu==='2029'));\nvar yy=0;eval('//var ' +xx+'yy = -1');\nif(LineTerminators!==true){if(yy!==0){throw new Test262Error('#'+uu+' ');}}\nelse{if(yy!==-1){throw new Test262Error('#'+uu+' ');}}\n}catch(e){throw new Test262Error('#'+uu+' ');}\n}}}}void 0;" = none := by kernel_rfl

end JsProof.Test262.CommentUnits.Tests

#print axioms JsProof.Test262.CommentUnits.Digits
#print axioms JsProof.Test262.CommentUnits.Digits.Valid
#print axioms JsProof.Test262.CommentUnits.Digits.rank
#print axioms JsProof.Test262.CommentUnits.Digits.spell
#print axioms JsProof.Test262.CommentUnits.digits
#print axioms JsProof.Test262.CommentUnits.digits_valid
#print axioms JsProof.Test262.CommentUnits.pack
#print axioms JsProof.Test262.CommentUnits.complete
#print axioms JsProof.Test262.CommentUnits.unpack
#print axioms JsProof.Test262.CommentUnits.Digits.inverse
#print axioms JsProof.Test262.CommentUnits.Digits.limit
#print axioms JsProof.Test262.CommentUnits.unique
#print axioms JsProof.Test262.CommentUnits.parsed
#print axioms JsProof.Test262.CommentUnits.digit_nonspace
#print axioms JsProof.Test262.CommentUnits.numeric
#print axioms JsProof.Test262.CommentUnits.unit
#print axioms JsProof.Test262.CommentUnits.alphabet
#print axioms JsProof.Test262.CommentUnits.element
#print axioms JsProof.Test262.CommentUnits.cells
#print axioms JsProof.Test262.CommentUnits.heap
#print axioms JsProof.Test262.CommentUnits.correct
#print axioms JsProof.Test262.CommentUnits.table
#print axioms JsProof.Test262.CommentUnits.lookup
#print axioms JsProof.Test262.CommentUnits.Slots
#print axioms JsProof.Test262.CommentUnits.slots
#print axioms JsProof.Test262.CommentUnits.label_eq
#print axioms JsProof.Test262.CommentUnits.classified
#print axioms JsProof.Test262.CommentUnits.lines
#print axioms JsProof.Test262.CommentUnits.line
#print axioms JsProof.Test262.CommentUnits.delimited
#print axioms JsProof.Test262.CommentUnits.lineSource
#print axioms JsProof.Test262.CommentUnits.blockSource
#print axioms JsProof.Test262.CommentUnits.scan
#print axioms JsProof.Test262.CommentUnits.line_scan
#print axioms JsProof.Test262.CommentUnits.block_scan
#print axioms JsProof.Test262.CommentUnits.read
#print axioms JsProof.Test262.CommentUnits.parseText
#print axioms JsProof.Test262.CommentUnits.line_read
#print axioms JsProof.Test262.CommentUnits.block_read
#print axioms JsProof.Test262.CommentUnits.zero
#print axioms JsProof.Test262.CommentUnits.minusOne
#print axioms JsProof.Test262.CommentUnits.engine
#print axioms JsProof.Test262.CommentUnits.Ran
#print axioms JsProof.Test262.CommentUnits.skipped
#print axioms JsProof.Test262.CommentUnits.written
#print axioms JsProof.Test262.CommentUnits.answer
#print axioms JsProof.Test262.CommentUnits.cell
#print axioms JsProof.Test262.CommentUnits.line_run
#print axioms JsProof.Test262.CommentUnits.block_run
#print axioms JsProof.Test262.CommentUnits.changed_iff
#print axioms JsProof.Test262.CommentUnits.Line
#print axioms JsProof.Test262.CommentUnits.line_ok
#print axioms JsProof.Test262.CommentUnits.Block
#print axioms JsProof.Test262.CommentUnits.block_ok
#print axioms JsProof.Test262.CommentUnits.Nested
#print axioms JsProof.Test262.CommentUnits.sixteen
#print axioms JsProof.Test262.CommentUnits.nested
#print axioms JsProof.Test262.CommentUnits.Nested.atDigits
#print axioms JsProof.Test262.CommentUnits.Nested.once
#print axioms JsProof.Test262.CommentUnits.Linear
#print axioms JsProof.Test262.CommentUnits.linear
#print axioms JsProof.Test262.CommentUnits.Linear.atUnit
#print axioms JsProof.Test262.CommentUnits.mismatch
#print axioms JsProof.Test262.CommentUnits.expected
#print axioms JsProof.Test262.CommentUnits.Line.noThrow
#print axioms JsProof.Test262.CommentUnits.Block.noThrow
#print axioms JsProof.Test262.CommentUnits.Nested.writes
#print axioms JsProof.Test262.CommentUnits.Program
#print axioms JsProof.Test262.CommentUnits.marks
#print axioms JsProof.Test262.CommentUnits.approved
#print axioms JsProof.Test262.CommentUnits.Observed
#print axioms JsProof.Test262.CommentUnits.evaluated
#print axioms JsProof.Test262.CommentUnits.part
#print axioms JsProof.Test262.CommentUnits.lex
#print axioms JsProof.Test262.CommentUnits.scanned
#print axioms JsProof.Test262.CommentUnits.Reader
#print axioms JsProof.Test262.CommentUnits.tableRead
#print axioms JsProof.Test262.CommentUnits.loop
#print axioms JsProof.Test262.CommentUnits.label
#print axioms JsProof.Test262.CommentUnits.classification
#print axioms JsProof.Test262.CommentUnits.failure
#print axioms JsProof.Test262.CommentUnits.failLine
#print axioms JsProof.Test262.CommentUnits.failBlock
#print axioms JsProof.Test262.CommentUnits.guarded
#print axioms JsProof.Test262.CommentUnits.catchStart
#print axioms JsProof.Test262.CommentUnits.index
#print axioms JsProof.Test262.CommentUnits.fromChar
#print axioms JsProof.Test262.CommentUnits.nestedLoops
#print axioms JsProof.Test262.CommentUnits.oneLoop
#print axioms JsProof.Test262.CommentUnits.parse
#print axioms JsProof.Test262.CommentUnits.Pass
#print axioms JsProof.Test262.CommentUnits.verified
#print axioms JsProof.Test262.CommentUnits.Pass.replay
