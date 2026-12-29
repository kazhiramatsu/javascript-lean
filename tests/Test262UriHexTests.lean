import Test262UriHex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriHex.Tests

open JsProof.Values

def source (s : String) := ((lex s).toOption.bind parse).map approved

example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%\"+String.fromCharCode(indexJ)+\"1\");result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = some true := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%1\"+String.fromCharCode(indexJ));result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = some true := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%E2\"+\"%A0%\"+String.fromCharCode(indexJ,indexJ));result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = some true := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%F2%\"+String.fromCharCode(indexJ,indexJ)+\"%AB%A3\");result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = some true := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%C3\"+\"%A0%\"+String.fromCharCode(indexJ,indexJ));result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = some false := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%E2\"+\"%A0%\"+String.fromCharCode(indexI,indexJ));result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = none := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[57,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%\"+String.fromCharCode(indexJ)+\"1\");result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = none := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ\n++){try{decodeURIComponent(\"%\"+String.fromCharCode(indexJ)+\"1\");result=false;}catch(e){if((e instanceof URIError)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = none := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%\"+String.fromCharCode(indexJ)+\"1\");result=false;}catch(e){if((e instanceof URIError)===true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = none := by kernel_rfl
example : source "var result=true;var interval=[[0,47],[58,64],[71,96],[103,0xFFFF]];for(var indexI=0;indexI<interval.length;indexI++){for(var indexJ=interval[indexI][0];indexJ<=interval[indexI][1];indexJ++){try{decodeURIComponent(\"%1\"+String.fromCharCode(indexJ));result=false;}catch(e){if((e instanceof Error)!==true){result=false;}}}}if(result!==true){throw new Test262Error(\"case\");}" = none := by kernel_rfl

example : total intervals = 65514 := by kernel_rfl
example : Selected 47 := selected_iff.mpr ⟨by decide,rfl⟩
example : Selected 103 := selected_iff.mpr ⟨by decide,rfl⟩
example : Selected 0xD800 := selected_iff.mpr ⟨by decide,rfl⟩
example : Selected 0xFFFF := selected_iff.mpr ⟨by decide,rfl⟩
example : ¬ Selected 48 := by decide
example : ¬ Selected 70 := by decide
example : ¬ Selected 102 := by decide
example : ¬ Selected 65536 := by decide


end JsProof.Test262.UriHex.Tests

#print axioms JsProof.Test262.UriHex.intervals
#print axioms JsProof.Test262.UriHex.Selected
#print axioms JsProof.Test262.UriHex.agrees
#print axioms JsProof.Test262.UriHex.ascii
#print axioms JsProof.Test262.UriHex.no_hex
#print axioms JsProof.Test262.UriHex.selected_iff
#print axioms JsProof.Test262.UriHex.width
#print axioms JsProof.Test262.UriHex.total
#print axioms JsProof.Test262.UriHex.positions
#print axioms JsProof.Test262.UriHex.members
#print axioms JsProof.Test262.UriHex.coverage
#print axioms JsProof.Test262.UriHex.Hole
#print axioms JsProof.Test262.UriHex.Hole.two
#print axioms JsProof.Test262.UriHex.Hole.argument
#print axioms JsProof.Test262.UriHex.Hole.approved
#print axioms JsProof.Test262.UriHex.Generated
#print axioms JsProof.Test262.UriHex.generated
#print axioms JsProof.Test262.UriHex.failed
#print axioms JsProof.Test262.UriHex.reject
#print axioms JsProof.Test262.UriHex.Program
#print axioms JsProof.Test262.UriHex.approved
#print axioms JsProof.Test262.UriHex.Visit
#print axioms JsProof.Test262.UriHex.Traversed
#print axioms JsProof.Test262.UriHex.execute
#print axioms JsProof.Test262.UriHex.Traversed.allocations
#print axioms JsProof.Test262.UriHex.Exit
#print axioms JsProof.Test262.UriHex.Finished
#print axioms JsProof.Test262.UriHex.exit_actual
#print axioms JsProof.Test262.UriHex.Finished.unique
#print axioms JsProof.Test262.UriHex.Executes
#print axioms JsProof.Test262.UriHex.all
#print axioms JsProof.Test262.UriHex.lex
#print axioms JsProof.Test262.UriHex.Read.cell
#print axioms JsProof.Test262.UriHex.Read.cells
#print axioms JsProof.Test262.UriHex.Read.declarations
#print axioms JsProof.Test262.UriHex.Read.get
#print axioms JsProof.Test262.UriHex.Read.iteration
#print axioms JsProof.Test262.UriHex.Read.front
#print axioms JsProof.Test262.UriHex.Read.insert
#print axioms JsProof.Test262.UriHex.Read.fill
#print axioms JsProof.Test262.UriHex.Read.binding
#print axioms JsProof.Test262.UriHex.Read.caught
#print axioms JsProof.Test262.UriHex.Read.failure
#print axioms JsProof.Test262.UriHex.parse
#print axioms JsProof.Test262.UriHex.Pass
#print axioms JsProof.Test262.UriHex.verified
#print axioms JsProof.Test262.UriHex.Pass.replay
