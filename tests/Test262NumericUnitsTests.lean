import Test262NumericUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericUnits.Tests

open JsProof.Values



def source (s : String) := (lex s).toOption.bind parse

def small := "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)){if(parseFloat(\"0.1e1\"+String.fromCharCode(index))!==1){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}"
def wide := "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)&&(index<65)||(index>0x005a)&&(index<97)||(index>122)){if(parseInt(\"1Z\"+String.fromCharCode(index),36)!==71){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}"

example : source small = some .floating := by kernel_rfl
example : source wide = some .integer := by kernel_rfl

example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0031)||(index>57)){if(parseFloat(\"0.1e1\"+String.fromCharCode(index))!==1){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)||(index<65)||(index>0x005a)&&(index<97)||(index>122)){if(parseInt(\"1Z\"+String.fromCharCode(index),36)!==71){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)){if(parseFloat(\"0.1e1\"+String.fromCharCode(index))!==1){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw\nnew Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)&&(index<65)||(index>0x005a)&&(index<97)||(index>122)){if(parseInt(\"1Z\"+String.fromCharCode(index),36)!==71){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;count++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)&&(index<65)||(index>0x005a)&&(index<97)||(index>122)){if(parseInt(\"1Y\"+String.fromCharCode(index),36)!==71){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65536; index++){if((index<0x0030)||(index>57)){if(parseFloat(\"0.1e1\"+String.fromCharCode(index))!==1){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl
example : source "var errorCount=0; var count=0; var indexP; var indexO=0; for(var index=0; index<=65535; index++){if((index<0x0030)||(index>57)){if(parseFloat(\"0.1e1\"+String.fromCharCode(index))!==1){if(indexO===0){indexO=index;}else{if((index-indexP)!==1){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");} indexO=index;}} indexP=index;errorCount++;}count\n++;}} if(errorCount>0){if ((indexP-indexO)!==0) {var hexP=decimalToHexString(indexP);var hexO=decimalToHexString(indexO);throw new Test262Error(\"x\"+hexO+\"...\"+hexP+\"!\");}else{var hexP=decimalToHexString(indexP);throw new Test262Error(\"x\"+hexP+\"!\");}throw new Test262Error(\"errors\"+errorCount+\" with \"+count+\" tries\");}" = none := by kernel_rfl

example : NumericText.digit 10 48 = some 0 := by kernel_rfl
example : NumericPrefix.digit36 36 122 = some 35 := by kernel_rfl
example : tests .integer 123 = true := by kernel_rfl
example : tests .integer 122 = false := by kernel_rfl
example : (floating 48).eval NumericPrefix.reject = some (.ofNat 1000000000) := by kernel_rfl
example : (integer 65).call.eval NumericPrefix.literal = some (.ofNat 2566) := by kernel_rfl
example : (integer 65535).call.eval NumericPrefix.reject = none := by kernel_rfl
example : (integer 65535).call.eval NumericPrefix.literal = some (.ofNat 71) := by kernel_rfl
example : Observe .floating NumericPrefix.reject 55296 := observe (by decide) rfl True.intro
example : Observe .integer NumericPrefix.literal 57343 := observe (by decide) rfl rfl
example : Executes .floating NumericPrefix.reject (state .floating 65536) .undef :=
  (run (op:=.floating) True.intro).mpr ⟨rfl,rfl⟩
example : ¬ Executes .integer NumericPrefix.reject t v := conditional


end JsProof.Test262.NumericUnits.Tests

#print axioms JsProof.Test262.NumericUnits.Kind
#print axioms JsProof.Test262.NumericUnits.tests
#print axioms JsProof.Test262.NumericUnits.decimal_boundary
#print axioms JsProof.Test262.NumericUnits.Gaps
#print axioms JsProof.Test262.NumericUnits.gaps
#print axioms JsProof.Test262.NumericUnits.integer_boundary
#print axioms JsProof.Test262.NumericUnits.code
#print axioms JsProof.Test262.NumericUnits.exponent
#print axioms JsProof.Test262.NumericUnits.floating
#print axioms JsProof.Test262.NumericUnits.no_power
#print axioms JsProof.Test262.NumericUnits.no_decimal
#print axioms JsProof.Test262.NumericUnits.longest
#print axioms JsProof.Test262.NumericUnits.floating_value
#print axioms JsProof.Test262.NumericUnits.floating_call
#print axioms JsProof.Test262.NumericUnits.integer
#print axioms JsProof.Test262.NumericUnits.ended
#print axioms JsProof.Test262.NumericUnits.integer_good
#print axioms JsProof.Test262.NumericUnits.Assumes
#print axioms JsProof.Test262.NumericUnits.literal
#print axioms JsProof.Test262.NumericUnits.integer_call
#print axioms JsProof.Test262.NumericUnits.rejected
#print axioms JsProof.Test262.NumericUnits.count
#print axioms JsProof.Test262.NumericUnits.delta
#print axioms JsProof.Test262.NumericUnits.check
#print axioms JsProof.Test262.NumericUnits.ascii
#print axioms JsProof.Test262.NumericUnits.above
#print axioms JsProof.Test262.NumericUnits.update
#print axioms JsProof.Test262.NumericUnits.bound
#print axioms JsProof.Test262.NumericUnits.totals
#print axioms JsProof.Test262.NumericUnits.request
#print axioms JsProof.Test262.NumericUnits.target
#print axioms JsProof.Test262.NumericUnits.Observe
#print axioms JsProof.Test262.NumericUnits.observe
#print axioms JsProof.Test262.NumericUnits.State
#print axioms JsProof.Test262.NumericUnits.state
#print axioms JsProof.Test262.NumericUnits.Step
#print axioms JsProof.Test262.NumericUnits.advance
#print axioms JsProof.Test262.NumericUnits.Step.unique
#print axioms JsProof.Test262.NumericUnits.Executes
#print axioms JsProof.Test262.NumericUnits.run
#print axioms JsProof.Test262.NumericUnits.conditional
#print axioms JsProof.Test262.NumericUnits.Read.Words
#print axioms JsProof.Test262.NumericUnits.Read.Parser
#print axioms JsProof.Test262.NumericUnits.Read.scan
#print axioms JsProof.Test262.NumericUnits.Read.prefixTokens
#print axioms JsProof.Test262.NumericUnits.Read.compare
#print axioms JsProof.Test262.NumericUnits.Read.guardTokens
#print axioms JsProof.Test262.NumericUnits.Read.invoke
#print axioms JsProof.Test262.NumericUnits.lex
#print axioms JsProof.Test262.NumericUnits.Read.differences
#print axioms JsProof.Test262.NumericUnits.Read.hex
#print axioms JsProof.Test262.NumericUnits.Read.throwAt
#print axioms JsProof.Test262.NumericUnits.Read.expression
#print axioms JsProof.Test262.NumericUnits.Read.message
#print axioms JsProof.Test262.NumericUnits.Read.diagnostics
#print axioms JsProof.Test262.NumericUnits.Read.increment
#print axioms JsProof.Test262.NumericUnits.Read.caught
#print axioms JsProof.Test262.NumericUnits.Read.afterLoop
#print axioms JsProof.Test262.NumericUnits.Program
#print axioms JsProof.Test262.NumericUnits.parse
#print axioms JsProof.Test262.NumericUnits.Pass
#print axioms JsProof.Test262.NumericUnits.verified
#print axioms JsProof.Test262.NumericUnits.Pass.replay
#print axioms JsProof.Test262.NumericUnits.Pass.unconditional
#print axioms JsProof.Test262.NumericUnits.Pass.under_exact
