import Test262UriUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriUnits.Tests

open JsProof.Values

def inspect (helper : Bool) (s : String) : Bool :=
  match (lex s).toOption.bind parse with
  | none => false
  | some p => approved helper p

example : approved false (.raw .uri) = false := by kernel_rfl
example : approved true (.same .component "uriMark" [[44]]) = false := by kernel_rfl
example : approved false (.compare .component [[43]] [[37,50,66]] 1) = true := by kernel_rfl
example : approved false (.compare .component [[43]] [[37,50,66]] 0) = false := by kernel_rfl
example : approved false (.compare .component [[43]] [] 1) = false := by kernel_rfl
example : inspect false "var uriAlpha=['Y','~','A'];for(var indexC=0;indexC<uriAlpha.length;indexC++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = true := by kernel_rfl
example : inspect false "var uriReserved=[\"%23\",\"%3D\"];var uriReserved_=[\"#\",\"=\"];for(var indexC=0;indexC<2;indexC++){var str=uriReserved_[indexC];if(encodeURIComponent(str)!==uriReserved[indexC]){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = true := by kernel_rfl
example : inspect true "for(var indexI=0;indexI<=65535;indexI++){if(indexI!==0x25){try{var str=String.fromCharCode(indexI);var differs=decodeURI(str)!==str;}catch(e){throw new Test262Error(\"bad\"+decimalToHexString(indexI)+\"!\");}if(differs){throw new Test262Error(\"wrong\"+decimalToHexString(indexI)+\"!\");}}}" = true := by kernel_rfl
example : inspect false "var uriAlpha=['Y','%','A'];for(var indexC=0;indexC<uriAlpha.length;indexC++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriAlpha=['Y','~','A'];for(var indexC=0;indexC<uriMark.length;indexC++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var str=['Y','~','A'];for(var indexC=0;indexC<uriAlpha.length;indexC++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriAlpha=['Y','~','A'];for(var indexC=0;indexC<uriAlpha.length;indexC\n++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriAlpha=['Y','~','A'];for(var indexC=0;indexC<uriAlpha.length;indexC++){var str=uriAlpha[indexC];if(encodeURI(str)!==str){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}};" = false := by kernel_rfl
example : inspect false "var uriReserved=[\"%23\",\"%3D\"];var uriReserved_=[\"#\",\"=\"];for(var indexC=0;indexC<3;indexC++){var str=uriReserved_[indexC];if(encodeURIComponent(str)!==uriReserved[indexC]){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriReserved=[\"%23\",\"%3d\"];var uriReserved_=[\"#\",\"=\"];for(var indexC=0;indexC<2;indexC++){var str=uriReserved_[indexC];if(encodeURIComponent(str)!==uriReserved[indexC]){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriReserved=[\"%23\",\"%3D\"];var uriReserved_=[\"#\",\"=\"];for(var indexC=0;indexC<2;indexC++){var str=uriReserved_[indexC];if(encodeURI(str)!==uriReserved[indexC]){throw new Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect false "var uriReserved=[\"%23\",\"%3D\"];var uriReserved_=[\"#\",\"=\"];for(var indexC=0;indexC<2;indexC++){var str=uriReserved_[indexC];if(encodeURIComponent(str)!==uriReserved[indexC]){throw\nnew Test262Error(\"position\"+(indexC+1)+\"value\"+str);}}" = false := by kernel_rfl
example : inspect true "for(var indexI=0;indexI<=65534;indexI++){if(indexI!==0x25){try{var str=String.fromCharCode(indexI);var differs=decodeURI(str)!==str;}catch(e){throw new Test262Error(\"bad\"+decimalToHexString(indexI)+\"!\");}if(differs){throw new Test262Error(\"wrong\"+decimalToHexString(indexI)+\"!\");}}}" = false := by kernel_rfl
example : inspect true "for(var indexI=0;indexI<=65535;indexI++){if(indexI!==0x24){try{var str=String.fromCharCode(indexI);var differs=decodeURI(str)!==str;}catch(e){throw new Test262Error(\"bad\"+decimalToHexString(indexI)+\"!\");}if(differs){throw new Test262Error(\"wrong\"+decimalToHexString(indexI)+\"!\");}}}" = false := by kernel_rfl
example : inspect true "for(var indexI=0;indexI<=65535;indexI++){if(indexI!==0x25){try{var str=String.fromCharCode(indexI);var differs=decodeURI(str)!==str;}catch(e){throw new Test262Error(\"bad\"+decimalToHexString(indexI)+\"!\");}if(str){throw new Test262Error(\"wrong\"+decimalToHexString(indexI)+\"!\");}}}" = false := by kernel_rfl
example : inspect true "for(var indexI=0;indexI<=65535;indexI++){if(indexI!==0x25){{var str=String.fromCharCode(indexI);var differs=decodeURI(str)!==str;}catch(e){throw new Test262Error(\"bad\"+decimalToHexString(indexI)+\"!\");}if(differs){throw new Test262Error(\"wrong\"+decimalToHexString(indexI)+\"!\");}}}" = false := by kernel_rfl

end JsProof.Test262.UriUnits.Tests

#print axioms JsProof.Test262.UriUnits.steps
#print axioms JsProof.Test262.UriUnits.Raw
#print axioms JsProof.Test262.UriUnits.raw
#print axioms JsProof.Test262.UriUnits.all_units
#print axioms JsProof.Test262.UriUnits.text
#print axioms JsProof.Test262.UriUnits.check
#print axioms JsProof.Test262.UriUnits.Checked
#print axioms JsProof.Test262.UriUnits.check_iff
#print axioms JsProof.Test262.UriUnits.Checked.length
#print axioms JsProof.Test262.UriUnits.Checked.index
#print axioms JsProof.Test262.UriUnits.Item
#print axioms JsProof.Test262.UriUnits.Checked.lookup
#print axioms JsProof.Test262.UriUnits.Checked.loop
#print axioms JsProof.Test262.UriUnits.Program
#print axioms JsProof.Test262.UriUnits.Program.helper
#print axioms JsProof.Test262.UriUnits.Program.stop
#print axioms JsProof.Test262.UriUnits.Program.calls
#print axioms JsProof.Test262.UriUnits.valid
#print axioms JsProof.Test262.UriUnits.Loop
#print axioms JsProof.Test262.UriUnits.valid_iff
#print axioms JsProof.Test262.UriUnits.Checks
#print axioms JsProof.Test262.UriUnits.checkProgram
#print axioms JsProof.Test262.UriUnits.check_program
#print axioms JsProof.Test262.UriUnits.approved
#print axioms JsProof.Test262.UriUnits.Runs
#print axioms JsProof.Test262.UriUnits.approved_iff
#print axioms JsProof.Test262.UriUnits.raw_excludes_percent
#print axioms JsProof.Test262.UriUnits.Read.report
#print axioms JsProof.Test262.UriUnits.Read.raw
#print axioms JsProof.Test262.UriUnits.Read.entries
#print axioms JsProof.Test262.UriUnits.Read.literal
#print axioms JsProof.Test262.UriUnits.Read.columns
#print axioms JsProof.Test262.UriUnits.Read.indexed
#print axioms JsProof.Test262.UriUnits.Read.compare
#print axioms JsProof.Test262.UriUnits.Read.list
#print axioms JsProof.Test262.UriUnits.lex
#print axioms JsProof.Test262.UriUnits.parse
#print axioms JsProof.Test262.UriUnits.Pass
#print axioms JsProof.Test262.UriUnits.verified
#print axioms JsProof.Test262.UriUnits.Pass.replay
