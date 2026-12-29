import Test262UriReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriReject.Tests

open JsProof.Values

def source (s : String) := ((lex s).toOption.bind parse).map approved

def sample0 := "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xE1;index<=0xE5;index++){count++;var hex=decimalToPercentHexString(index);try{decodeURI(hex+\"%A0\");}catch(e){if((e instanceof URIError)===true)continue;}if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}"
example : source sample0 = some true := by kernel_rfl

def sample1 := "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xE1;index<=0xE5;index++){count++;var str=\"\";var result=true;for(var len=0;len<4;len++){var hex=decimalToPercentHexString(index);try{decodeURIComponent(hex+str);}catch(e){if((e instanceof URIError)===true)continue;}result=false;str=str+\"1\";}if(result!==true){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}"
example : source sample1 = some true := by kernel_rfl

def sample2 := "var errorCount=0; var count=0; var indexP; var indexO=0; for(var indexB=0xE1;indexB<=0xE5;indexB++){count++;var hexB=decimalToPercentHexString(indexB);var result=true;for(var indexC=0xC0;indexC<=0xFF;indexC++){var hexC=decimalToPercentHexString(indexC); try{decodeURI(hexB+\"%A0\"+hexC);}catch(e){if((e instanceof URIError)===true)continue;}result=false;}if(result!==true){if(indexO===0){indexO=indexB;}else{if((indexB-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=indexB;}}indexP=indexB;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}"
example : source sample2 = some true := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xDC;index<=0xE5;index++){count++;var hex=decimalToPercentHexString(index);try{decodeURI(hex+\"%A0\");}catch(e){if((e instanceof URIError)===true)continue;}if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = some false := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xE1;index<=0xE5;index\n++){count++;var hex=decimalToPercentHexString(index);try{decodeURI(hex+\"%A0\");}catch(e){if((e instanceof URIError)===true)continue;}if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xE1;index<=0xE5;index++){count++;var str=\"\";var result=true;for(var len=0;len<4;len++){var hex=decimalToPercentHexString(index);try{decodeURIComponent(hex+str);}catch(e){if((e instanceof URIError)===true)break;}result=false;str=str+\"1\";}if(result!==true){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0xE1;index<=0xE5;index++){count++;var str=\"\";var result=true;for(var len=0;len<0;len++){var hex=decimalToPercentHexString(index);try{decodeURIComponent(hex+str);}catch(e){if((e instanceof URIError)===true)continue;}result=false;str=str+\"1\";}if(result!==true){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = some false := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var indexB=0xE1;indexB<=0xE5;indexB++){count++;var hexB=decimalToPercentHexString(indexB);var result=true;for(var indexC=0xBF;indexC<=0xFF;indexC++){var hexC=decimalToPercentHexString(indexC); try{decodeURI(hexB+\"%A0\"+hexC);}catch(e){if((e instanceof URIError)===true)continue;}result=false;}if(result!==true){if(indexO===0){indexO=indexB;}else{if((indexB-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=indexB;}}indexP=indexB;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var indexB=0xE1;indexB<=0xE5;indexB++){count++;var hexB=decimalToPercentHexString(indexB);var result=true;for(var indexC=0xC0;indexC<=0xFF;indexC++){var hexC=decimalToPercentHexString(indexC); try{decodeURI(hexB+\"%A0\"+hexC);}catch(e){if((e instanceof Error)===true)continue;}result=false;}if(result!==true){if(indexO===0){indexO=indexB;}else{if((indexB-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=indexB;}}indexP=indexB;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var indexB=0xE1;indexB<=0xE5;indexB++){count--;var hexB=decimalToPercentHexString(indexB);var result=true;for(var indexC=0xC0;indexC<=0xFF;indexC++){var hexC=decimalToPercentHexString(indexC); try{decodeURI(hexB+\"%A0\"+hexC);}catch(e){if((e instanceof URIError)===true)continue;}result=false;}if(result!==true){if(indexO===0){indexO=indexB;}else{if((indexB-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}indexO=indexB;}}indexP=indexB;errorCount++;}}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"..\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"?\"+hexP+\"!\");}throw new Test262Error(\"x\"+errorCount+\"!\"+count+\"!\");}" = none := by kernel_rfl

example : helper 9 = some [37,48,57] := by kernel_rfl
example : helper 255 = some [37,70,70] := by kernel_rfl
example : approved ⟨.component,248,255,.one []⟩ = true := by kernel_rfl
example : approved ⟨.uri,192,223,.one [37,65,48]⟩ = false := by kernel_rfl
example : approved ⟨.component,240,247,.badByte 2 [] false⟩ = true := by kernel_rfl
example : approved ⟨.component,240,247,.badByte 3 [] false⟩ = false := by kernel_rfl
example : approved ⟨.uri,193,193,.missingTail 9⟩ = true := by kernel_rfl
example : approved ⟨.uri,235,210,.missingTail 9⟩ = false := by kernel_rfl
example : approved ⟨.uri,250,256,.one []⟩ = false := by kernel_rfl
example : approved ⟨.uri,126,127,.one []⟩ = false := by kernel_rfl


end JsProof.Test262.UriReject.Tests

#print axioms JsProof.Test262.UriReject.native
#print axioms JsProof.Test262.UriReject.Ready
#print axioms JsProof.Test262.UriReject.ready
#print axioms JsProof.Test262.UriReject.readParent
#print axioms JsProof.Test262.UriReject.ops
#print axioms JsProof.Test262.UriReject.instanceOf
#print axioms JsProof.Test262.UriReject.prototype
#print axioms JsProof.Test262.UriReject.read
#print axioms JsProof.Test262.UriReject.caught
#print axioms JsProof.Test262.UriReject.Ready.build
#print axioms JsProof.Test262.UriReject.trap
#print axioms JsProof.Test262.UriReject.Converts
#print axioms JsProof.Test262.UriReject.convert
#print axioms JsProof.Test262.UriReject.Reject
#print axioms JsProof.Test262.UriReject.Caught
#print axioms JsProof.Test262.UriReject.catchable
#print axioms JsProof.Test262.UriReject.Caught.growth
#print axioms JsProof.Test262.UriReject.Caught.continues
#print axioms JsProof.Test262.UriReject.Repeated
#print axioms JsProof.Test262.UriReject.repeat_all
#print axioms JsProof.Test262.UriReject.Repeated.growth
#print axioms JsProof.Test262.UriReject.repeated_catches
#print axioms JsProof.Test262.UriReject.caught_count
#print axioms JsProof.Test262.UriReject.table
#print axioms JsProof.Test262.UriReject.lowFour
#print axioms JsProof.Test262.UriReject.helper
#print axioms JsProof.Test262.UriReject.checkByte
#print axioms JsProof.Test262.UriReject.byte_cases
#print axioms JsProof.Test262.UriReject.format
#print axioms JsProof.Test262.UriReject.rejected
#print axioms JsProof.Test262.UriReject.rejection
#print axioms JsProof.Test262.UriReject.pad
#print axioms JsProof.Test262.UriReject.pad_length
#print axioms JsProof.Test262.UriReject.pad_valid
#print axioms JsProof.Test262.UriReject.bad_follow
#print axioms JsProof.Test262.UriReject.compose
#print axioms JsProof.Test262.UriReject.broken
#print axioms JsProof.Test262.UriReject.breaks
#print axioms JsProof.Test262.UriReject.pair
#print axioms JsProof.Test262.UriReject.Shape
#print axioms JsProof.Test262.UriReject.Program
#print axioms JsProof.Test262.UriReject.Shape.first
#print axioms JsProof.Test262.UriReject.Shape.count
#print axioms JsProof.Test262.UriReject.Shape.ready
#print axioms JsProof.Test262.UriReject.Shape.input
#print axioms JsProof.Test262.UriReject.Shape.check
#print axioms JsProof.Test262.UriReject.Program.rows
#print axioms JsProof.Test262.UriReject.Program.test
#print axioms JsProof.Test262.UriReject.approved
#print axioms JsProof.Test262.UriReject.Covers
#print axioms JsProof.Test262.UriReject.Program.stop
#print axioms JsProof.Test262.UriReject.approved_iff
#print axioms JsProof.Test262.UriReject.Shape.rejects
#print axioms JsProof.Test262.UriReject.Covers.rejects
#print axioms JsProof.Test262.UriReject.unchanged
#print axioms JsProof.Test262.UriReject.Row
#print axioms JsProof.Test262.UriReject.Traversed
#print axioms JsProof.Test262.UriReject.Covers.traverse
#print axioms JsProof.Test262.UriReject.Traversed.count
#print axioms JsProof.Test262.UriReject.Covers.control
#print axioms JsProof.Test262.UriReject.Exit
#print axioms JsProof.Test262.UriReject.finish
#print axioms JsProof.Test262.UriReject.Executes
#print axioms JsProof.Test262.UriReject.success
#print axioms JsProof.Test262.UriReject.postcondition
#print axioms JsProof.Test262.UriReject.Read.Words
#print axioms JsProof.Test262.UriReject.Read.Parser
#print axioms JsProof.Test262.UriReject.Read.hexadecimal
#print axioms JsProof.Test262.UriReject.Read.scan
#print axioms JsProof.Test262.UriReject.Read.mode
#print axioms JsProof.Test262.UriReject.Read.loop
#print axioms JsProof.Test262.UriReject.Read.handler
#print axioms JsProof.Test262.UriReject.Read.whereCall
#print axioms JsProof.Test262.UriReject.lex
#print axioms JsProof.Test262.UriReject.Read.marker
#print axioms JsProof.Test262.UriReject.Read.suffix
#print axioms JsProof.Test262.UriReject.Read.percent
#print axioms JsProof.Test262.UriReject.Read.keeping
#print axioms JsProof.Test262.UriReject.Read.failure
#print axioms JsProof.Test262.UriReject.Read.checkResult
#print axioms JsProof.Test262.UriReject.Read.bodyBad
#print axioms JsProof.Test262.UriReject.Read.bodyShort
#print axioms JsProof.Test262.UriReject.Read.bodyOne
#print axioms JsProof.Test262.UriReject.Read.errorBody
#print axioms JsProof.Test262.UriReject.Read.script
#print axioms JsProof.Test262.UriReject.parse
#print axioms JsProof.Test262.UriReject.Pass
#print axioms JsProof.Test262.UriReject.verified
#print axioms JsProof.Test262.UriReject.Pass.replay
#print axioms JsProof.Test262.UriReject.Pass.all_inputs
