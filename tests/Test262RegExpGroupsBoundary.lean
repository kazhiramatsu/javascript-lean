import Test262RegExpGroups
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroups.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_jump : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits\n++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_minus : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length+1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_previous : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-2];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var bucket=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',bucket);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_hidden : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:other,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_target : accepted "var bucket;var rx=/x/;other.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_reference : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,other);" = false := by kernel_rfl

theorem excluded_global : accepted "var bucket;var rx=/x/g;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);" = false := by kernel_rfl

theorem excluded_end : accepted "var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);bucket=0;" = false := by kernel_rfl

end JsProof.Test262.RegExpGroups.Boundary

#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_jump
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_minus
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_previous
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_hidden
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpGroups.Boundary.excluded_end
