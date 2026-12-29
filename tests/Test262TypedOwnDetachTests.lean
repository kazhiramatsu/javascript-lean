import Test262TypedOwnDetach
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnDetach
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedOwnDetach.lexAll
#print axioms JsProof.Test262.TypedOwnDetach.parse
#print axioms JsProof.Test262.TypedOwnDetach.verify
#print axioms JsProof.Test262.TypedOwnDetach.no_keys
#print axioms JsProof.Test262.TypedOwnDetach.no_fields
#print axioms JsProof.Test262.TypedOwnDetach.empty
#print axioms JsProof.Test262.TypedOwnDetach.bare
#print axioms JsProof.Test262.TypedOwnDetach.projected
#print axioms JsProof.Test262.TypedOwnDetach.verified
#print axioms JsProof.Test262.TypedOwnDetach.passBoth

#print axioms JsProof.Objects.ForIn.Silent.terminates
#print axioms JsProof.Objects.ForIn.Silent.hidden
#print axioms JsProof.Objects.ForIn.Walk.empty_body
#print axioms JsProof.Objects.ForIn.Silent.no_visits
#print axioms JsProof.Objects.ForIn.Silent.only

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem emptyDetached : probeScript "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);$DETACHBUFFER(sample.buffer);let count=0;for(var key in sample){count++;}assert.sameValue(count,0);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnDetach.emptyDetached

theorem claimOne : probeScript "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);$DETACHBUFFER(sample.buffer);let count=0;for(var key in sample){count++;}assert.sameValue(count,1);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnDetach.claimOne

theorem liveBuffer : probeScript "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);let count=0;for(var key in sample){count++;}assert.sameValue(count,0);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnDetach.liveBuffer

theorem alteredCounter : probeScript "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);$DETACHBUFFER(sample.buffer);let count=0;for(var key in sample){counter++;}assert.sameValue(count,0);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnDetach.alteredCounter
end JsProof.Test262.TypedOwnDetach
