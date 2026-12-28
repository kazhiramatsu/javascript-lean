import Test262IteratorActuals
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorActuals.lexAll
#print axioms JsProof.Test262.IteratorActuals.parse
#print axioms JsProof.Test262.IteratorActuals.Program.check
#print axioms JsProof.Test262.IteratorActuals.updated
#print axioms JsProof.Test262.IteratorActuals.assigned
#print axioms JsProof.Test262.IteratorActuals.aliases
#print axioms JsProof.Test262.IteratorActuals.outside
#print axioms JsProof.Test262.IteratorActuals.methods
#print axioms JsProof.Test262.IteratorActuals.materialized
#print axioms JsProof.Test262.IteratorActuals.materialized_read
#print axioms JsProof.Test262.IteratorActuals.prepared
#print axioms JsProof.Test262.IteratorActuals.written
#print axioms JsProof.Test262.IteratorActuals.replaced
#print axioms JsProof.Test262.IteratorActuals.stored
#print axioms JsProof.Test262.IteratorActuals.assign_formal
#print axioms JsProof.Test262.IteratorActuals.assign_frame
#print axioms JsProof.Test262.IteratorActuals.resize_frame
#print axioms JsProof.Test262.IteratorActuals.named_link
#print axioms JsProof.Test262.IteratorActuals.named_separate
#print axioms JsProof.Test262.IteratorActuals.mapped_reads
#print axioms JsProof.Test262.IteratorActuals.stable
#print axioms JsProof.Test262.IteratorActuals.iterated
#print axioms JsProof.Test262.IteratorActuals.actual_seen
#print axioms JsProof.Test262.IteratorActuals.steps_iff
#print axioms JsProof.Test262.IteratorActuals.Steps.boundaries
#print axioms JsProof.Test262.IteratorActuals.run_iff
#print axioms JsProof.Test262.IteratorActuals.Passed.unique
#print axioms JsProof.Test262.IteratorActuals.outer_strict
#print axioms JsProof.Test262.IteratorActuals.by_directive
#print axioms JsProof.Test262.IteratorActuals.check_iff
#print axioms JsProof.Test262.IteratorActuals.pass

def accepted (strict : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (fun p => p.check strict)
  | _ => false

theorem linked_results : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],9);assert.sameValue(b,7);result=iterator.next();assert.sameValue(result.value,9);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = true := by
  kernel_rfl

theorem unmapped : accepted false "(function(a,b,c){'use strict';var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],17);assert.sameValue(b,19);result=iterator.next();assert.sameValue(result.value,17);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = true := by
  kernel_rfl

theorem cannot_restart : accepted false "(function(a,b,c){'use strict';var iterator=arguments[Symbol.iterator]();var result;iterator.next();iterator.next();iterator.next();iterator.next();arguments[3]=99;arguments.length=4;result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}(17,19,23));" = true := by
  kernel_rfl

theorem real_extension : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;iterator.next();iterator.next();arguments[3]=11;arguments.length=4;result=iterator.next();result=iterator.next();assert.sameValue(result.value,11);assert.sameValue(result.done,false);}(17,19,23));" = true := by
  kernel_rfl

theorem hidden_index : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;arguments.length=1;assert.sameValue(arguments[2],23);iterator.next();result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}(17,19,23));" = true := by
  kernel_rfl

theorem hole : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;arguments.length=6;iterator.next();iterator.next();iterator.next();result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,false);arguments[4]=3n;result=iterator.next();assert.sameValue(result.value,3n);assert.sameValue(result.done,false);}(17,19,23));" = true := by
  kernel_rfl

theorem not_linked : accepted false "(function(a,b,c){'use strict';var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],9);assert.sameValue(b,19);result=iterator.next();assert.sameValue(result.value,17);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = false := by
  kernel_rfl

theorem preserved : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;arguments.length=1;assert.sameValue(arguments[2],undefined);iterator.next();result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}(17,19,23));" = false := by
  kernel_rfl

theorem escape : accepted false "(function(a,b,c){'use\\x20strict';var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],17);assert.sameValue(b,19);result=iterator.next();assert.sameValue(result.value,17);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = false := by
  kernel_rfl

theorem strict_outer : accepted true "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],9);assert.sameValue(b,7);result=iterator.next();assert.sameValue(result.value,9);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = false := by
  kernel_rfl

theorem inherits : accepted true "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;a=9;arguments[1]=7;assert.sameValue(arguments[0],17);assert.sameValue(b,19);result=iterator.next();assert.sameValue(result.value,17);assert.sameValue(result.done,false);result=iterator.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);}(17,19,23));" = true := by
  kernel_rfl

theorem wrong_length : accepted false "(function(a,b,c){var iterator=arguments[Symbol.iterator]();var result;iterator.next();iterator.next();arguments[3]=11;arguments.length=3;result=iterator.next();result=iterator.next();assert.sameValue(result.value,11);assert.sameValue(result.done,false);}(17,19,23));" = false := by
  kernel_rfl
end JsProof.Test262.IteratorActuals
