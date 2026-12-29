import Test262UriOctets
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriOctets.Tests

open JsProof.Values

open JsProof.Test262.Runtime

def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;for(var indexB1=194;indexB1<=223;indexB1++){var hexB1=decimalToPercentHexString(indexB1);for(var indexB2=128;indexB2<=191;indexB2++){count++;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);var index=(indexB1&0x1f)*0x40+(indexB2&0x3f);if(decodeURI(hexB1_B2)===String.fromCharCode(index))continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some true := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;for(var indexB1=224;indexB1<=239;indexB1++){var hexB1=decimalToPercentHexString(indexB1);for(var indexB2=128;indexB2<=191;indexB2++){if((indexB1===224)&&(indexB2<=159))continue;if((indexB1===237)&&(160<=indexB2))continue;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);for(var indexB3=128;indexB3<=191;indexB3++){count++;var hexB1_B2_B3=hexB1_B2+decimalToPercentHexString(indexB3);var index=(indexB1&0x0f)*0x1000+(indexB2&0x3f)*0x40+(indexB3&0x3f);if(decodeURIComponent(hexB1_B2_B3)===String.fromCharCode(index))continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some true := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;for(var indexB1=240;indexB1<=244;indexB1++){var hexB1=decimalToPercentHexString(indexB1);for(var indexB2=128;indexB2<=191;indexB2++){if((indexB1===240)&&(indexB2<=159))continue;if((indexB1===244)&&(indexB2>=144))continue;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);for(var indexB3=128;indexB3<=191;indexB3++){var hexB1_B2_B3=hexB1_B2+decimalToPercentHexString(indexB3);for(var indexB4=128;indexB4<=191;indexB4++){var hexB1_B2_B3_B4=hexB1_B2_B3+decimalToPercentHexString(indexB4);count++;var index=(indexB1&0x07)*0x40000+(indexB2&0x3f)*0x1000+(indexB3&0x3f)*0x40+(indexB4&0x3f);var L=((index-0x10000)&0x03ff)+0xdc00;var H=(((index-0x10000)>>10)&0x03ff)+0xd800;if(decodeURI(hexB1_B2_B3_B4)===String.fromCharCode(H,L))continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some true := by kernel_rfl

def branch (k : Width) (s : String) := ((lex s).toOption.bind (Read.suffix k)).isSome

example : branch .two "for(var indexB2=128;indexB2<=191;indexB2++){count++;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);" = true := by kernel_rfl
example : branch .two "for(var indexB2=128;indexB2<=191;indexB2++){var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);count++;" = false := by kernel_rfl
example : branch .two "for(var indexB2=128;indexB2<=192;indexB2++){count++;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);" = false := by kernel_rfl
example : branch .two "for(var indexB2=128;indexB2<=191;indexB2++){count++;var hexB1_B2=hexB1+decimalToPercentHexString(indexB1);" = false := by kernel_rfl
example : branch .two "for(var indexB2=128;indexB2<=191;indexB2++){count\n++;var hexB1_B2=hexB1+decimalToPercentHexString(indexB2);" = false := by kernel_rfl
example : Read.width 193 223 = none := by kernel_rfl
example : Read.width 240 245 = none := by kernel_rfl
example : Width.two.pairs = 1920 := by kernel_rfl
example : Width.three.pairs = 960 := by kernel_rfl
example : Width.four.pairs = 240 := by kernel_rfl
example : skip .three 224 159 = true := by kernel_rfl
example : skip .three 237 159 = false := by kernel_rfl
example : skip .three 237 160 = true := by kernel_rfl
example : skip .four 240 159 = true := by kernel_rfl
example : skip .four 240 160 = false := by kernel_rfl
example : skip .four 244 143 = false := by kernel_rfl
example : skip .four 244 144 = true := by kernel_rfl
example : head .two 194 128 = 128 := by kernel_rfl
example : extend (head .three 239 191) 191 = 65535 := by kernel_rfl
example : extend (extend (head .four 240 160) 128) 128 = 131072 := by kernel_rfl
example : extend (extend (head .four 244 143) 191) 191 = 1114111 := by kernel_rfl
example : [highUnit 1114111,lowUnit 1114111] = [0xDBFF,0xDFFF] := by kernel_rfl
example : skip .four 240 144 = true ∧ Four .uri 240 144 128 128 :=
  additional .uri (by decide) (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
example : Four .component 244 143 191 191 :=
  (runs ⟨.component,.four⟩).supplementary ⟨by decide,by decide,⟨by decide,by decide⟩,rfl⟩
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩


end JsProof.Test262.UriOctets.Tests

#print axioms JsProof.Test262.UriOctets.Val
#print axioms JsProof.Test262.UriOctets.num
#print axioms JsProof.Test262.UriOctets.op
#print axioms JsProof.Test262.UriOctets.Exact
#print axioms JsProof.Test262.UriOctets.Exact.literal
#print axioms JsProof.Test262.UriOctets.Exact.units
#print axioms JsProof.Test262.UriOctets.Exact.composed
#print axioms JsProof.Test262.UriOctets.Exact.add
#print axioms JsProof.Test262.UriOctets.Exact.multiply
#print axioms JsProof.Test262.UriOctets.Exact.subtract
#print axioms JsProof.Test262.UriOctets.Exact.shift
#print axioms JsProof.Test262.UriOctets.Exact.low
#print axioms JsProof.Test262.UriOctets.Exact.high
#print axioms JsProof.Test262.UriOctets.Width
#print axioms JsProof.Test262.UriOctets.Width.first
#print axioms JsProof.Test262.UriOctets.Width.size
#print axioms JsProof.Test262.UriOctets.Width.stop
#print axioms JsProof.Test262.UriOctets.Width.base
#print axioms JsProof.Test262.UriOctets.Width.suffix
#print axioms JsProof.Test262.UriOctets.Width.start
#print axioms JsProof.Test262.UriOctets.Width.limit
#print axioms JsProof.Test262.UriOctets.cont
#print axioms JsProof.Test262.UriOctets.head
#print axioms JsProof.Test262.UriOctets.extend
#print axioms JsProof.Test262.UriOctets.skip
#print axioms JsProof.Test262.UriOctets.Live
#print axioms JsProof.Test262.UriOctets.inside
#print axioms JsProof.Test262.UriOctets.good
#print axioms JsProof.Test262.UriOctets.good_two
#print axioms JsProof.Test262.UriOctets.good_three
#print axioms JsProof.Test262.UriOctets.good_four
#print axioms JsProof.Test262.UriOctets.Live.check
#print axioms JsProof.Test262.UriOctets.Live.bound
#print axioms JsProof.Test262.UriOctets.outside
#print axioms JsProof.Test262.UriOctets.limited
#print axioms JsProof.Test262.UriOctets.below
#print axioms JsProof.Test262.UriOctets.atLeast
#print axioms JsProof.Test262.UriOctets.range3
#print axioms JsProof.Test262.UriOctets.range4
#print axioms JsProof.Test262.UriOctets.band
#print axioms JsProof.Test262.UriOctets.peel
#print axioms JsProof.Test262.UriOctets.byte
#print axioms JsProof.Test262.UriOctets.cut2
#print axioms JsProof.Test262.UriOctets.cut3
#print axioms JsProof.Test262.UriOctets.cut4
#print axioms JsProof.Test262.UriOctets.index2
#print axioms JsProof.Test262.UriOctets.index3
#print axioms JsProof.Test262.UriOctets.index4
#print axioms JsProof.Test262.UriOctets.left
#print axioms JsProof.Test262.UriOctets.right
#print axioms JsProof.Test262.UriOctets.indexed2
#print axioms JsProof.Test262.UriOctets.expand3
#print axioms JsProof.Test262.UriOctets.expand4
#print axioms JsProof.Test262.UriOctets.formula3
#print axioms JsProof.Test262.UriOctets.formula4
#print axioms JsProof.Test262.UriOctets.indexed3
#print axioms JsProof.Test262.UriOctets.indexed4
#print axioms JsProof.Test262.UriOctets.lowUnit
#print axioms JsProof.Test262.UriOctets.highUnit
#print axioms JsProof.Test262.UriOctets.lowExpr
#print axioms JsProof.Test262.UriOctets.highExpr
#print axioms JsProof.Test262.UriOctets.low_ten
#print axioms JsProof.Test262.UriOctets.plus_limit
#print axioms JsProof.Test262.UriOctets.remainder
#print axioms JsProof.Test262.UriOctets.SurrogatePair
#print axioms JsProof.Test262.UriOctets.pair
#print axioms JsProof.Test262.UriOctets.Formatted
#print axioms JsProof.Test262.UriOctets.format
#print axioms JsProof.Test262.UriOctets.small
#print axioms JsProof.Test262.UriOctets.append
#print axioms JsProof.Test262.UriOctets.one
#print axioms JsProof.Test262.UriOctets.decoded
#print axioms JsProof.Test262.UriOctets.Two
#print axioms JsProof.Test262.UriOctets.Three
#print axioms JsProof.Test262.UriOctets.Four
#print axioms JsProof.Test262.UriOctets.decoded2
#print axioms JsProof.Test262.UriOctets.decoded3
#print axioms JsProof.Test262.UriOctets.decoded4
#print axioms JsProof.Test262.UriOctets.Program
#print axioms JsProof.Test262.UriOctets.Visit
#print axioms JsProof.Test262.UriOctets.Row
#print axioms JsProof.Test262.UriOctets.First
#print axioms JsProof.Test262.UriOctets.following
#print axioms JsProof.Test262.UriOctets.visit
#print axioms JsProof.Test262.UriOctets.stop_bound
#print axioms JsProof.Test262.UriOctets.every
#print axioms JsProof.Test262.UriOctets.Row.live
#print axioms JsProof.Test262.UriOctets.additional
#print axioms JsProof.Test262.UriOctets.accumulate
#print axioms JsProof.Test262.UriOctets.kept
#print axioms JsProof.Test262.UriOctets.Width.pairs
#print axioms JsProof.Test262.UriOctets.Width.calls
#print axioms JsProof.Test262.UriOctets.Width.helpers
#print axioms JsProof.Test262.UriOctets.Width.expected
#print axioms JsProof.Test262.UriOctets.Width.formats
#print axioms JsProof.Test262.UriOctets.counted
#print axioms JsProof.Test262.UriOctets.Bump
#print axioms JsProof.Test262.UriOctets.Counted
#print axioms JsProof.Test262.UriOctets.increments
#print axioms JsProof.Test262.UriOctets.condition
#print axioms JsProof.Test262.UriOctets.Runs
#print axioms JsProof.Test262.UriOctets.Runs.rows
#print axioms JsProof.Test262.UriOctets.runs
#print axioms JsProof.Test262.UriOctets.approved
#print axioms JsProof.Test262.UriOctets.approved_iff
#print axioms JsProof.Test262.UriOctets.Read.width
#print axioms JsProof.Test262.UriOctets.Read.width_bounds
#print axioms JsProof.Test262.UriOctets.Read.continuation
#print axioms JsProof.Test262.UriOctets.Read.skipIf
#print axioms JsProof.Test262.UriOctets.Read.filter
#print axioms JsProof.Test262.UriOctets.Read.join
#print axioms JsProof.Test262.UriOctets.Read.suffix
#print axioms JsProof.Test262.UriOctets.Read.masked
#print axioms JsProof.Test262.UriOctets.Read.weighted
#print axioms JsProof.Test262.UriOctets.Read.index
#print axioms JsProof.Test262.UriOctets.Read.surrogate
#print axioms JsProof.Test262.UriOctets.Read.encodedName
#print axioms JsProof.Test262.UriOctets.Read.check
#print axioms JsProof.Test262.UriOctets.Read.close
#print axioms JsProof.Test262.UriOctets.lex
#print axioms JsProof.Test262.UriOctets.parse
#print axioms JsProof.Test262.UriOctets.Pass
#print axioms JsProof.Test262.UriOctets.verified
#print axioms JsProof.Test262.UriOctets.Pass.replay
#print axioms JsProof.Test262.UriOctets.Pass.every
#print axioms JsProof.Test262.UriOctets.Runs.supplementary
