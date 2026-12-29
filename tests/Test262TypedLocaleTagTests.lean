import Test262TypedLocaleCapture
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

open TypedArrays.Locale (formed from_pieces)
open ArrayJoin (Picks render)
open TypedLocale (Site Hook Memory piece ops initial present)
open TypedLocaleFormat.Literal (tag1 tag2 ReadsSeparator MakesTags)
open TypedLocaleFormat.Read (separator)
open TypedLocale.Read (method hook variableArray build sample reset)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedLocaleTag.lexAll
#print axioms JsProof.Test262.TypedLocaleTag.parse
#print axioms JsProof.Test262.TypedLocaleTag.verify
#print axioms JsProof.Test262.TypedLocaleTag.tag_step
#print axioms JsProof.Test262.TypedLocaleTag.checked
#print axioms JsProof.Test262.TypedLocaleTag.length
#print axioms JsProof.Test262.TypedLocaleTag.verified
#print axioms JsProof.Test262.TypedLocaleTag.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem textTag : probeScript "var separator=['',''].toLocaleString();var calls;Number.prototype.toLocaleString=function(){return{toString:function(){calls++;return 'hacks'+calls;},valueOf:function(){throw new Test262Error('guard');}};};var arr=[3,7];var expected=['hacks1','hacks2'].join(separator);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));calls=0;assert.sameValue(sample.toLocaleString(),expected);assert.sameValue(calls,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleTag.textTag

theorem valueTag : probeScript "var separator=['',''].toLocaleString();var calls;BigInt.prototype.toLocaleString=function(){return{toString:undefined,valueOf:function(){calls++;return 'hacks'+calls;}};};var expected=['hacks1','hacks2'].join(separator);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,7n]));calls=0;assert.sameValue(sample.toLocaleString(),expected);assert.sameValue(calls,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleTag.valueTag

theorem wrongOrder : probeScript "var separator=['',''].toLocaleString();var calls;Number.prototype.toLocaleString=function(){return{toString:function(){calls++;return 'hacks'+calls;},valueOf:function(){throw new Test262Error('guard');}};};var arr=[3,7];var expected=['hacks2','hacks2'].join(separator);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));calls=0;assert.sameValue(sample.toLocaleString(),expected);assert.sameValue(calls,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleTag.wrongOrder

theorem wrongCount : probeScript "var separator=['',''].toLocaleString();var calls;BigInt.prototype.toLocaleString=function(){return{toString:undefined,valueOf:function(){calls++;return 'hacks'+calls;}};};var expected=['hacks1','hacks2'].join(separator);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,7n]));calls=0;assert.sameValue(sample.toLocaleString(),expected);assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleTag.wrongCount

theorem helperNeeded : probeScript "var separator=['',''].toLocaleString();var calls;BigInt.prototype.toLocaleString=function(){calls.push(this);return 'hacks'+calls.length;};var expected=['hacks1','hacks2'].join(separator);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,7n]));calls=[];assert.sameValue(sample.toLocaleString(),expected);assert(compareArray(new TA(calls),sample),'values');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleTag.helperNeeded
end JsProof.Test262.TypedLocaleTag

namespace JsProof.Test262.TypedLocaleCapture
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.TypedLocaleCapture.lexAll
#print axioms JsProof.Test262.TypedLocaleCapture.parse
#print axioms JsProof.Test262.TypedLocaleCapture.verify
#print axioms JsProof.Test262.TypedLocaleCapture.pushed
#print axioms JsProof.Test262.TypedLocaleCapture.fresh
#print axioms JsProof.Test262.TypedLocaleCapture.captured
#print axioms JsProof.Test262.TypedLocaleCapture.saved
#print axioms JsProof.Test262.TypedLocaleCapture.compared
#print axioms JsProof.Test262.TypedLocaleCapture.verified
#print axioms JsProof.Test262.TypedLocaleCapture.passBoth
def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem boxed : probeScript "var separator=['',''].toLocaleString();var calls;Number.prototype.toLocaleString=function(){calls.push(this);return 'hacks'+calls.length;};var arr=[3,7];var expected=['hacks1','hacks2'].join(separator);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));calls=[];assert.sameValue(sample.toLocaleString(),expected);assert(compareArray(new TA(calls),sample),'values');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleCapture.boxed

theorem boxedBig : probeScript "var separator=['',''].toLocaleString();var calls;BigInt.prototype.toLocaleString=function(){calls.push(this);return 'hacks'+calls.length;};var expected=['hacks1','hacks2'].join(separator);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,7n]));calls=[];assert.sameValue(sample.toLocaleString(),expected);assert(compareArray(new TA(calls),sample),'values');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleCapture.boxedBig

theorem badCall : probeScript "var separator=['',''].toLocaleString();var calls;Number.prototype.toLocaleString=function(){calls.push(0);return 'hacks'+calls.length;};var arr=[3,7];var expected=['hacks1','hacks2'].join(separator);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));calls=[];assert.sameValue(sample.toLocaleString(),expected);assert(compareArray(new TA(calls),sample),'values');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleCapture.badCall

theorem badCtor : probeScript "var separator=['',''].toLocaleString();var calls;BigInt.prototype.toLocaleString=function(){calls.push(this);return 'hacks'+calls.length;};var expected=['hacks1','hacks2'].join(separator);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,7n]));calls=[];assert.sameValue(sample.toLocaleString(),expected);assert(compareArray(new BigInt64Array(calls),sample),'values');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleCapture.badCtor

end JsProof.Test262.TypedLocaleCapture
