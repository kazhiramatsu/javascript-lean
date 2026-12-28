import Test262IteratorReentry
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorReentry.local_read
#print axioms JsProof.Test262.IteratorReentry.prepared
#print axioms JsProof.Test262.IteratorReentry.accessed
#print axioms JsProof.Test262.IteratorReentry.measured
#print axioms JsProof.Test262.IteratorReentry.busy_receiver
#print axioms JsProof.Test262.IteratorReentry.entered
#print axioms JsProof.Test262.IteratorReentry.recursion
#print axioms JsProof.Test262.IteratorReentry.length_taken
#print axioms JsProof.Test262.IteratorReentry.contrast
#print axioms JsProof.Test262.IteratorReentry.quiet
#print axioms JsProof.Test262.IteratorReentry.nested_key
#print axioms JsProof.Test262.IteratorReentry.same_index
#print axioms JsProof.Test262.IteratorReentry.older
#print axioms JsProof.Test262.IteratorReentry.pull_iff
#print axioms JsProof.Test262.IteratorReentry.Pulled.stepped
#print axioms JsProof.Test262.IteratorReentry.accepted_iff
#print axioms JsProof.Test262.IteratorReentry.Accepted.earlier
#print axioms JsProof.Test262.IteratorReentry.Accepted.key
#print axioms JsProof.Test262.IteratorReentry.length_literal
#print axioms JsProof.Test262.IteratorReentry.preserves_slot
#print axioms JsProof.Test262.IteratorReentry.Accepted.keyHistory
#print axioms JsProof.Test262.IteratorReentry.run_iff
#print axioms JsProof.Test262.IteratorReentry.check_iff
#print axioms JsProof.Test262.IteratorReentry.Passed.unique
#print axioms JsProof.Test262.IteratorReentry.passBoth
#print axioms JsProof.Test262.IteratorReentry.lexAll
#print axioms JsProof.Test262.IteratorReentry.parse
#print axioms JsProof.Test262.IteratorReentry.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem indices : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 7;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,0);assert.sameValue(outerKey,0);assert.sameValue(iterator.next().value,1);" = true :=
  by kernel_rfl

theorem values : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 5;}};iterator=Array.prototype.values.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,'zero');assert.sameValue(outerKey,'zero');assert.sameValue(iterator.next().value,'one');" = true :=
  by kernel_rfl

theorem pair_key : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 3;}};iterator=Array.prototype.entries.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey[0],0);assert.sameValue(outerKey[0],0);assert.sameValue(iterator.next().value[0],1);" = true :=
  by kernel_rfl

theorem pair_value : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 2;}};iterator=Array.prototype.entries.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey[1],'zero');assert.sameValue(outerKey[1],'zero');assert.sameValue(iterator.next().value[1],'one');" = true :=
  by kernel_rfl

theorem empty : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return -3;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,undefined);assert.sameValue(outerKey,undefined);assert.sameValue(iterator.next().value,undefined);" = true :=
  by kernel_rfl

theorem unseen : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 4;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,0);assert.sameValue(outerKey,1);assert.sameValue(iterator.next().value,2);" = false :=
  by kernel_rfl

theorem counted_twice : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return 5;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,0);assert.sameValue(outerKey,0);assert.sameValue(iterator.next().value,2);" = false :=
  by kernel_rfl

theorem line_terminator : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=iterator.next().value;}return\n8;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,0);assert.sameValue(outerKey,0);assert.sameValue(iterator.next().value,1);" = false :=
  by kernel_rfl

theorem different_receiver : accepted "var iterator;var nested=false;var nestedKey;var arrayLike={0:'zero',1:'one',get length(){if(!nested){nested=true;nestedKey=arrayLike.next().value;}return 8;}};iterator=Array.prototype.keys.call(arrayLike);var outerKey=iterator.next().value;assert.sameValue(nestedKey,0);assert.sameValue(outerKey,0);assert.sameValue(iterator.next().value,1);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorReentry
