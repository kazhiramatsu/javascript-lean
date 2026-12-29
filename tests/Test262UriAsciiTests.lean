import Test262UriAscii
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriAscii.Tests

open JsProof.Values

def inspect (s : String) := (lex s).toOption.bind parse

example : route ⟨true,.uri⟩ 59 = .reserved 0 := by kernel_rfl
example : route ⟨true,.component⟩ 59 = .convert := by kernel_rfl
example : route ⟨true,.component⟩ 122 = .unescaped 60 := by kernel_rfl
example : route ⟨true,.uri⟩ 35 = .hash := by kernel_rfl
example : route ⟨false,.uri⟩ 65 = .convert := by kernel_rfl
example : route ⟨false,.uri⟩ 35 = .hash := by kernel_rfl
example : route ⟨false,.component⟩ 35 = .convert := by kernel_rfl
example : route ⟨true,.component⟩ 37 = .convert := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];l:for(var indexB1=0;indexB1<=127;indexB1++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(hex===uriReserved[indexC])continue l;}if(hex===\"#\")continue;if(decodeURI(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some ⟨false,.uri⟩ := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;for(var indexB1=0;indexB1<=127;indexB1++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);if(decodeURIComponent(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some ⟨false,.component⟩ := by kernel_rfl
example : inspect "var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(uriReserved[indexC]===str)continue l;}for(indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(\"#\"===str)continue l;if(encodeURI(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some ⟨true,.uri⟩ := by kernel_rfl
example : inspect "var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(encodeURIComponent(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = some ⟨true,.component⟩ := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];l:for(var indexB1=0;indexB1<=127;indexB1++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(hex===uriReserved[indexC])continue\nl;}if(hex===\"#\")continue;if(decodeURI(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];l:for(var indexB1=0;indexB1<=127;indexB1++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(hex===uriReserved[indexC])continue l;}if(hex===\"#\")continue;if(decodeURIComponent(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];l:for(var indexB1=0;indexB1<=128;indexB1++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(hex===uriReserved[indexC])continue l;}if(hex===\"#\")continue;if(decodeURI(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var errorCount=0;var count=0;var indexP;var indexO=0;for(var indexB1=0;indexB1<=127;indexB1\n++){count++;var hexB1=decimalToPercentHexString(indexB1);var index=indexB1;var hex=String.fromCharCode(index);if(decodeURIComponent(hexB1)===hex)continue;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];var uriUnescaped=[\"_\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(uriReserved[indexC]===str)continue l;}for(indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(\"#\"===str)continue l;if(encodeURI(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var uriReserved=[\";\",\"/\",\"?\",\":\",\"@\",\"&\",\"=\",\"+\",\"$\",\",\"];var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriReserved.length;indexC++){if(uriReserved[indexC]===str)continue l;}for(indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(\"%\"===str)continue l;if(encodeURI(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(encodeURIComponent(str).toLowerCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue;}if(encodeURIComponent(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl
example : inspect "var uriUnescaped=[\"-\",\"_\",\".\",\"!\",\"~\",\"*\",\"'\",\"(\",\")\",\"A\",\"B\",\"C\",\"D\",\"E\",\"F\",\"G\",\"H\",\"I\",\"J\",\"K\",\"L\",\"M\",\"N\",\"O\",\"P\",\"Q\",\"R\",\"S\",\"T\",\"U\",\"V\",\"W\",\"X\",\"Y\",\"Z\",\"a\",\"b\",\"c\",\"d\",\"e\",\"f\",\"g\",\"h\",\"i\",\"j\",\"k\",\"l\",\"m\",\"n\",\"o\",\"p\",\"q\",\"r\",\"s\",\"t\",\"u\",\"v\",\"w\",\"x\",\"y\",\"z\",\"0\",\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\"];var errorCount=0;var count=0;var indexP;var indexO=0;l:for(var index=0;index<=127;index++){count++;var str=String.fromCharCode(index);for(var indexC=0;indexC<uriUnescaped.length;indexC++){if(uriUnescaped[indexC]===str)continue l;}if(encodeURI(str).toUpperCase()===decimalToPercentHexString(index))continue l;if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}indexO=index;}}indexP=index;errorCount++;}if(errorCount>0){if((indexP-indexO)!==0){var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"from\"+hexO+\"to\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"single\"+hexP+\"!\");}throw new Test262Error(\"failed\"+errorCount+\"out of\"+count+\"!\");}" = none := by kernel_rfl

end JsProof.Test262.UriAscii.Tests

#print axioms JsProof.Test262.UriAscii.Fixed
#print axioms JsProof.Test262.UriAscii.Stable
#print axioms JsProof.Test262.UriAscii.good
#print axioms JsProof.Test262.UriAscii.percent
#print axioms JsProof.Test262.UriAscii.digits
#print axioms JsProof.Test262.UriAscii.digit
#print axioms JsProof.Test262.UriAscii.escape_stable
#print axioms JsProof.Test262.UriAscii.Stable.append
#print axioms JsProof.Test262.UriAscii.Stable.valid
#print axioms JsProof.Test262.UriAscii.Stable.decoded
#print axioms JsProof.Test262.UriAscii.Stable.upper
#print axioms JsProof.Test262.UriAscii.Stable.direct
#print axioms JsProof.Test262.UriAscii.byte_direct
#print axioms JsProof.Test262.UriAscii.reserved
#print axioms JsProof.Test262.UriAscii.unescaped
#print axioms JsProof.Test262.UriAscii.units
#print axioms JsProof.Test262.UriAscii.cell
#print axioms JsProof.Test262.UriAscii.find
#print axioms JsProof.Test262.UriAscii.Searched
#print axioms JsProof.Test262.UriAscii.searched
#print axioms JsProof.Test262.UriAscii.Searched.exact
#print axioms JsProof.Test262.UriAscii.Searched.hit
#print axioms JsProof.Test262.UriAscii.Searched.miss
#print axioms JsProof.Test262.UriAscii.Dense
#print axioms JsProof.Test262.UriAscii.reserved_reads
#print axioms JsProof.Test262.UriAscii.unescaped_reads
#print axioms JsProof.Test262.UriAscii.compares
#print axioms JsProof.Test262.UriAscii.coverage
#print axioms JsProof.Test262.UriAscii.lists
#print axioms JsProof.Test262.UriAscii.Program
#print axioms JsProof.Test262.UriAscii.Program.first
#print axioms JsProof.Test262.UriAscii.Program.second
#print axioms JsProof.Test262.UriAscii.Program.hash
#print axioms JsProof.Test262.UriAscii.Route
#print axioms JsProof.Test262.UriAscii.route
#print axioms JsProof.Test262.UriAscii.Filter
#print axioms JsProof.Test262.UriAscii.filter
#print axioms JsProof.Test262.UriAscii.Filter.unique
#print axioms JsProof.Test262.UriAscii.Program.skip
#print axioms JsProof.Test262.UriAscii.skip_iff
#print axioms JsProof.Test262.UriAscii.Filter.skipped
#print axioms JsProof.Test262.UriAscii.Program.events
#print axioms JsProof.Test262.UriAscii.Decoded
#print axioms JsProof.Test262.UriAscii.Encoded
#print axioms JsProof.Test262.UriAscii.decoded
#print axioms JsProof.Test262.UriAscii.encoded
#print axioms JsProof.Test262.UriAscii.Probe
#print axioms JsProof.Test262.UriAscii.Iteration
#print axioms JsProof.Test262.UriAscii.iteration
#print axioms JsProof.Test262.UriAscii.calls
#print axioms JsProof.Test262.UriAscii.Program.total
#print axioms JsProof.Test262.UriAscii.counted
#print axioms JsProof.Test262.UriAscii.Runs
#print axioms JsProof.Test262.UriAscii.runs
#print axioms JsProof.Test262.UriAscii.approved
#print axioms JsProof.Test262.UriAscii.approved_iff
#print axioms JsProof.Test262.UriAscii.Read.label
#print axioms JsProof.Test262.UriAscii.Read.fromChar
#print axioms JsProof.Test262.UriAscii.Read.continueOuter
#print axioms JsProof.Test262.UriAscii.Read.table
#print axioms JsProof.Test262.UriAscii.Read.search
#print axioms JsProof.Test262.UriAscii.Read.finish
#print axioms JsProof.Test262.UriAscii.Read.decode
#print axioms JsProof.Test262.UriAscii.Read.upper
#print axioms JsProof.Test262.UriAscii.Read.encode
#print axioms JsProof.Test262.UriAscii.lex
#print axioms JsProof.Test262.UriAscii.parse
#print axioms JsProof.Test262.UriAscii.Pass
#print axioms JsProof.Test262.UriAscii.verified
#print axioms JsProof.Test262.UriAscii.Pass.replay
#print axioms JsProof.Test262.UriAscii.Pass.every
