import Test262TypedOwnInfinity
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified)
open TypedArraySetup (Request Built Detached)
open TypedArrayStates (Layout)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish increment nat)
open TypedGetter (Small)

open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedStaticGate.Id (arrayProto src record valueOf)
open TypedInput (request)
open TypedInputCells (State Memory Event Place Stored compatible ops base emit
  unsupported member stored)
open TypedInputHooks (Shape sample literal)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedOwnInfinity.lexAll
#print axioms JsProof.Test262.TypedOwnInfinity.parse
#print axioms JsProof.Test262.TypedOwnInfinity.verify
#print axioms JsProof.Test262.TypedOwnInfinity.forms
#print axioms JsProof.Test262.TypedOwnInfinity.constructed
#print axioms JsProof.Test262.TypedOwnInfinity.infinity
#print axioms JsProof.Test262.TypedOwnInfinity.outer
#print axioms JsProof.Test262.TypedOwnInfinity.moved
#print axioms JsProof.Test262.TypedOwnInfinity.verified
#print axioms JsProof.Test262.TypedOwnInfinity.pass

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem oneConversion : probeScript "testWithTypedArrayConstructors(function(TA){let counter=0;let n={valueOf(){counter++; return 9;}};assert.sameValue(counter,0);let ta=new TA([n]);assert.sameValue(counter,1);$DETACHBUFFER(ta.buffer);with(ta){Infinity;assert.sameValue(counter,1);}},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnInfinity.oneConversion

theorem bigConversion : probeScript "testWithBigIntTypedArrayConstructors(function(TA){let counter=0;let n={valueOf(){counter++; return 9n;}};assert.sameValue(counter,0);let ta=new TA([n]);assert.sameValue(counter,1);$DETACHBUFFER(ta.buffer);with(ta){Infinity;assert.sameValue(counter,1);}},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnInfinity.bigConversion

theorem secondConversion : probeScript "testWithTypedArrayConstructors(function(TA){let counter=0;let n={valueOf(){counter++; return 9;}};assert.sameValue(counter,0);let ta=new TA([n]);assert.sameValue(counter,1);$DETACHBUFFER(ta.buffer);with(ta){Infinity;assert.sameValue(counter,2);}},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnInfinity.secondConversion

theorem typeMismatch : probeScript "testWithTypedArrayConstructors(function(TA){let counter=0;let n={valueOf(){counter++; return 9n;}};assert.sameValue(counter,0);let ta=new TA([n]);assert.sameValue(counter,1);$DETACHBUFFER(ta.buffer);with(ta){Infinity;assert.sameValue(counter,1);}},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnInfinity.typeMismatch

theorem noBreak : probeScript "testWithTypedArrayConstructors(function(TA){let counter=0;let n={valueOf(){counter++; return\n9;}};assert.sameValue(counter,0);let ta=new TA([n]);assert.sameValue(counter,1);$DETACHBUFFER(ta.buffer);with(ta){Infinity;assert.sameValue(counter,1);}},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnInfinity.noBreak
end JsProof.Test262.TypedOwnInfinity
