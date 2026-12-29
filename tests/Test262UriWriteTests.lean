import Test262UriWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriWrite.Tests

open JsProof.Values

open JsProof.Test262.Runtime
open UriCodec (Mode)

def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : valid (.highs []) = false := by kernel_rfl
example : valid (.lows []) = false := by kernel_rfl
example : valid (.highs [0xdc00,0xdfff]) = true := by kernel_rfl
example : valid (.lows [0xdbff,0xd800,0xdbff]) = true := by kernel_rfl
example : valid (.lows [0xdbff,0xdc00]) = false := by kernel_rfl
example : valid (.lows [0xd7ff]) = false := by kernel_rfl
example : valid (.highs [0xdbff]) = false := by kernel_rfl
example : valid (.highs [0xdc00,0xe000]) = false := by kernel_rfl
example : Plan.two.calls = 1920 := by kernel_rfl
example : Plan.before.calls = 53248 := by kernel_rfl
example : Plan.after.calls = 8192 := by kernel_rfl
example : (Plan.highs [56320,57342]).calls = 2048 := by kernel_rfl
example : (Plan.lows [55296,56319,55296]).calls = 3072 := by kernel_rfl
example : Plan.two.countFirst = true := by kernel_rfl
example : (Plan.highs [56320]).countFirst = false := by kernel_rfl
example : Read.bmp true 128 2047 = some .two := by kernel_rfl
example : Read.bmp false 128 2047 = none := by kernel_rfl
example : Read.bmp false 2048 55296 = none := by kernel_rfl
example : Read.pattern [55296] 56320 57344 = none := by kernel_rfl

def recognized (tokens : List Lexeme) (s : String) : Bool :=
  match (lex s).toOption with
  | none => false
  | some ts => (BufferSlots.Read.take tokens ts).isSome

example : recognized (Read.bytes "q" "b" 240 0x1C0000 262144)
    "var b=decimalToPercentHexString(240+(q&0x1c0000)/0x40000);" = true := by kernel_rfl
example : recognized (Read.bytes "q" "b" 240 0x1C0000 262144)
    "var b=decimalToPercentHexString(240+(q&0x1d0000)/0x40000);" = false := by kernel_rfl
example : recognized (Read.bytes "q" "b" 240 0x1C0000 262144)
    "var b=decimalToPercentHexString(240+(q&0x1c0000)/0x4000);" = false := by kernel_rfl
example : recognized (Read.scalar [.word "index"] Read.item)
    "var index1=(chars[indexC]-0xd800)*1024+(index-0xdc00)+65536;" = false := by kernel_rfl
example : recognized (Read.scalar Read.item [.word "index"])
    "var index1=(chars[indexC]-0xd800)*1024+(index-0xdc00)+65536;" = true := by kernel_rfl
example : Pair .uri 0xd800 0xdc00 := pair .uri ⟨by decide,by decide,by decide,by decide⟩
example : Pair .component 0xdbff 0xdfff := pair .component ⟨by decide,by decide,by decide,by decide⟩
example : Text.pairPoint 0xd83d 0xde00 = 0x1f600 := by kernel_rfl

example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=128;index<=2047;index++){count++;var hex1=decimalToPercentHexString(128+(index&0x3f));var hex2=decimalToPercentHexString(192+(index&0x7c0)/64);var str=String.fromCharCode(index);if(encodeURI(str).toUpperCase()===hex2+hex1)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some true := by kernel_rfl
example : inspect "var chars=[0xdc01,0xdffd];var errorCount=0;var count=0;var indexP;var indexO=0;for(var index=55296;index<=56319;index++){var res=true;for(var indexC=0;indexC<chars.length;indexC++){var index1=(index-55296)*0x400+(chars[indexC]-56320)+65536;var hex1=decimalToPercentHexString(128+(index1&0x3f));var hex2=decimalToPercentHexString(128+(index1&0xfc0)/64);var hex3=decimalToPercentHexString(128+(index1&0x3f000)/4096);var hex4=decimalToPercentHexString(240+(index1&0x1c0000)/262144);var str=String.fromCharCode(index,chars[indexC]);if(encodeURIComponent(str).toUpperCase()===hex4+hex3+hex2+hex1)continue;res=false;}if(res!==true){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}count++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some true := by kernel_rfl

end JsProof.Test262.UriWrite.Tests

#print axioms JsProof.Test262.UriWrite.Printed
#print axioms JsProof.Test262.UriWrite.low
#print axioms JsProof.Test262.UriWrite.octet
#print axioms JsProof.Test262.UriWrite.printed
#print axioms JsProof.Test262.UriWrite.room
#print axioms JsProof.Test262.UriWrite.final_byte
#print axioms JsProof.Test262.UriWrite.second_byte
#print axioms JsProof.Test262.UriWrite.third_byte
#print axioms JsProof.Test262.UriWrite.lead2
#print axioms JsProof.Test262.UriWrite.lead3
#print axioms JsProof.Test262.UriWrite.lead4
#print axioms JsProof.Test262.UriWrite.Helpers
#print axioms JsProof.Test262.UriWrite.Helpers.stable
#print axioms JsProof.Test262.UriWrite.Helpers.length
#print axioms JsProof.Test262.UriWrite.Helpers.unique
#print axioms JsProof.Test262.UriWrite.bytes2
#print axioms JsProof.Test262.UriWrite.bytes3
#print axioms JsProof.Test262.UriWrite.bytes4
#print axioms JsProof.Test262.UriWrite.helpers2
#print axioms JsProof.Test262.UriWrite.helpers3
#print axioms JsProof.Test262.UriWrite.helpers4
#print axioms JsProof.Test262.UriWrite.Compared
#print axioms JsProof.Test262.UriWrite.compared
#print axioms JsProof.Test262.UriWrite.point
#print axioms JsProof.Test262.UriWrite.point_exact
#print axioms JsProof.Test262.UriWrite.unit_code
#print axioms JsProof.Test262.UriWrite.Small
#print axioms JsProof.Test262.UriWrite.Medium
#print axioms JsProof.Test262.UriWrite.Pair
#print axioms JsProof.Test262.UriWrite.short
#print axioms JsProof.Test262.UriWrite.medium
#print axioms JsProof.Test262.UriWrite.pair
#print axioms JsProof.Test262.UriWrite.supplementary
#print axioms JsProof.Test262.UriWrite.complete
#print axioms JsProof.Test262.UriWrite.both
#print axioms JsProof.Test262.UriWrite.Plan
#print axioms JsProof.Test262.UriWrite.Plan.start
#print axioms JsProof.Test262.UriWrite.Plan.size
#print axioms JsProof.Test262.UriWrite.Plan.width
#print axioms JsProof.Test262.UriWrite.Plan.stop
#print axioms JsProof.Test262.UriWrite.Plan.calls
#print axioms JsProof.Test262.UriWrite.range
#print axioms JsProof.Test262.UriWrite.admissible
#print axioms JsProof.Test262.UriWrite.valid
#print axioms JsProof.Test262.UriWrite.range_at
#print axioms JsProof.Test262.UriWrite.ReadAt
#print axioms JsProof.Test262.UriWrite.repeated
#print axioms JsProof.Test262.UriWrite.Cell
#print axioms JsProof.Test262.UriWrite.cell
#print axioms JsProof.Test262.UriWrite.Program
#print axioms JsProof.Test262.UriWrite.size_limit
#print axioms JsProof.Test262.UriWrite.stop_limit
#print axioms JsProof.Test262.UriWrite.admissible_length
#print axioms JsProof.Test262.UriWrite.width_limit
#print axioms JsProof.Test262.UriWrite.call_range
#print axioms JsProof.Test262.UriWrite.Plan.countFirst
#print axioms JsProof.Test262.UriWrite.Checked
#print axioms JsProof.Test262.UriWrite.Outer
#print axioms JsProof.Test262.UriWrite.Outer.checked
#print axioms JsProof.Test262.UriWrite.loop
#print axioms JsProof.Test262.UriWrite.approved
#print axioms JsProof.Test262.UriWrite.Runs
#print axioms JsProof.Test262.UriWrite.approved_iff
#print axioms JsProof.Test262.UriWrite.Runs.every
#print axioms JsProof.Test262.UriWrite.Read.bytes
#print axioms JsProof.Test262.UriWrite.Read.two
#print axioms JsProof.Test262.UriWrite.Read.three
#print axioms JsProof.Test262.UriWrite.Read.four
#print axioms JsProof.Test262.UriWrite.Read.fromChar
#print axioms JsProof.Test262.UriWrite.Read.compare
#print axioms JsProof.Test262.UriWrite.Read.bmp
#print axioms JsProof.Test262.UriWrite.Read.single
#print axioms JsProof.Test262.UriWrite.Read.item
#print axioms JsProof.Test262.UriWrite.Read.scalar
#print axioms JsProof.Test262.UriWrite.Read.pattern
#print axioms JsProof.Test262.UriWrite.Read.pair
#print axioms JsProof.Test262.UriWrite.lex
#print axioms JsProof.Test262.UriWrite.parse
#print axioms JsProof.Test262.UriWrite.Pass
#print axioms JsProof.Test262.UriWrite.verified
#print axioms JsProof.Test262.UriWrite.Pass.replay
#print axioms JsProof.Test262.UriWrite.Pass.every
#print axioms JsProof.Test262.UriWrite.Runs.high
#print axioms JsProof.Test262.UriWrite.Runs.low
