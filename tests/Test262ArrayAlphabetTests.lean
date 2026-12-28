import Test262ArrayAlphabet
import Test262Reflexivity

/-!
Independent UTF-16, prefix, conversion, observation and ASI controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArraySort.complement
#print axioms JsProof.Objects.ArraySort.ceiling
#print axioms JsProof.Objects.ArraySort.reverse_lex
#print axioms JsProof.Objects.ArraySort.direction_le
#print axioms JsProof.Objects.ArraySort.direction_equal
#print axioms JsProof.Test262.ArrayAlphabet.lexAll
#print axioms JsProof.Test262.ArrayAlphabet.parse
#print axioms JsProof.Test262.ArrayAlphabet.verify
#print axioms JsProof.Test262.ArrayAlphabet.converted
#print axioms JsProof.Test262.ArrayAlphabet.string_ok
#print axioms JsProof.Test262.ArrayAlphabet.nan_ok
#print axioms JsProof.Test262.ArrayAlphabet.keyed
#print axioms JsProof.Test262.ArrayAlphabet.undefined_last
#print axioms JsProof.Test262.ArrayAlphabet.callback_order
#print axioms JsProof.Test262.ArrayAlphabet.callback_equal
#print axioms JsProof.Test262.ArrayAlphabet.certified
#print axioms JsProof.Test262.ArrayAlphabet.installed
#print axioms JsProof.Test262.ArrayAlphabet.tagged
#print axioms JsProof.Test262.ArrayAlphabet.prepare_key
#print axioms JsProof.Test262.ArrayAlphabet.executed
#print axioms JsProof.Test262.ArrayAlphabet.matched
#print axioms JsProof.Test262.ArrayAlphabet.compared
#print axioms JsProof.Test262.ArrayAlphabet.complete
#print axioms JsProof.Test262.ArrayAlphabet.sound
#print axioms JsProof.Test262.ArrayAlphabet.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem ascending : sample "var alphabetR=[\"ЖИ\",\"а\",\"Ж\"];var alphabet=[\"Ж\",\"ЖИ\",\"а\"];alphabetR.sort();var result=true;for(var i=0;i<3;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.ascending

theorem descending : sample "var alphabetR=[\"а\",\"ЖИ\",\"Ж\"];var alphabet=[\"Ж\",\"ЖИ\",\"а\"];var myComparefn=function(x,y){var xS=String(x);var yS=String(y);if(xS<yS)return 1\nif(xS>yS)return -1;return 0;}\nalphabet.sort(myComparefn);var result=true;for(var i=0;i<3;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.descending

theorem mixed : sample "var obj={valueOf:function(){return 8},toString:function(){return -8}};var alphabetR=[undefined,8,NaN,\"B\",obj,-7,Infinity,true];var alphabet=[-7,obj,8,\"B\",Infinity,NaN,true,undefined];alphabetR.sort();var result=true;for(var i=0;i<8;i++){if(!(isNaN(alphabetR[i])&&isNaN(alphabet[i]))){if(alphabetR[i]!==alphabet[i])result=false;}}if(result!==true){throw new Test262Error(\"mismatch\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.mixed

theorem borrowed : sample "var obj={valueOf:function(){return 8},toString:function(){return -8}};var alphabetR={0:3,1:undefined,2:obj,3:\"X\"};alphabetR.sort=Array.prototype.sort;alphabetR.length=4;var alphabet=[\"X\",3,obj,undefined];var myComparefn=function(x,y){var xS=String(x);var yS=String(y);if(xS<yS)return 1\nif(xS>yS)return -1;return 0;}\nalphabetR.sort(myComparefn);alphabetR.getClass=Object.prototype.toString;if(alphabetR.getClass()!==\"[object \"+\"Object\"+\"]\"){throw new Test262Error(\"bad tag\");}var result=true;for(var i=0;i<4;i++){if(!(isNaN(alphabetR[i])&&isNaN(alphabet[i]))){if(alphabetR[i]!==alphabet[i])result=false;}}if(result!==true){throw new Test262Error(\"mismatch\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.borrowed

theorem prefix_only : sample "var alphabetR=[\"ЖИ\",\"а\",\"Ж\"];var alphabet=[\"Ж\",\"ЖИ\",\"b\"];alphabetR.sort();var result=true;for(var i=0;i<2;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.prefix_only

theorem bad_match : sample "var alphabetR=[\"ЖИ\",\"а\",\"Ж\"];var alphabet=[\"Ж\",\"ЖИ\",\"b\"];alphabetR.sort();var result=true;for(var i=0;i<3;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.bad_match

theorem automatic_semicolon : sample "var alphabetR=[\"а\",\"ЖИ\",\"Ж\"];var alphabet=[\"Ж\",\"ЖИ\",\"а\"];var myComparefn=function(x,y){var xS=String(x);var yS=String(y);if(xS<yS)return 1 if(xS>yS)return -1;return 0;}\nalphabet.sort(myComparefn);var result=true;for(var i=0;i<3;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.automatic_semicolon

theorem uses_wrong_hint : sample "var obj={valueOf:function(){return 8},toString:function(){return 8}};var alphabetR={0:3,1:undefined,2:obj,3:\"X\"};alphabetR.sort=Array.prototype.sort;alphabetR.length=4;var alphabet=[\"X\",3,obj,undefined];var myComparefn=function(x,y){var xS=String(x);var yS=String(y);if(xS<yS)return 1\nif(xS>yS)return -1;return 0;}\nalphabetR.sort(myComparefn);alphabetR.getClass=Object.prototype.toString;if(alphabetR.getClass()!==\"[object \"+\"Object\"+\"]\"){throw new Test262Error(\"bad tag\");}var result=true;for(var i=0;i<4;i++){if(!(isNaN(alphabetR[i])&&isNaN(alphabet[i]))){if(alphabetR[i]!==alphabet[i])result=false;}}if(result!==true){throw new Test262Error(\"mismatch\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.uses_wrong_hint

theorem short_circuit_required : sample "var obj={valueOf:function(){return 8},toString:function(){return -8}};var alphabetR=[undefined,8,NaN,\"B\",obj,-7,Infinity,true];var alphabet=[-7,obj,8,\"B\",Infinity,NaN,true,undefined];alphabetR.sort();var result=true;for(var i=0;i<8;i++){if(!(isNaN(alphabetR[i])||isNaN(alphabet[i]))){if(alphabetR[i]!==alphabet[i])result=false;}}if(result!==true){throw new Test262Error(\"mismatch\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.short_circuit_required

theorem guard_required : sample "var obj={valueOf:function(){return 8},toString:function(){return -8}};var alphabetR=[undefined,8,NaN,\"B\",obj,-7,Infinity,true];var alphabet=[-7,obj,8,\"B\",Infinity,NaN,true,undefined];alphabetR.sort();var result=true;for(var i=0;i<8;i++){if(alphabetR[i]!==alphabet[i])result=false;}if(result!==true){throw new Test262Error(\"mismatch\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAlphabet.guard_required
end JsProof.Test262.ArrayAlphabet
