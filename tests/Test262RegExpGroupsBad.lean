import Test262RegExpGroups
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGroups.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_undefined : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=undefined;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);"# = some false := by kernel_rfl

theorem bad_null : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,'xyz');"# = some false := by kernel_rfl

theorem bad_count : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=3;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);bucket={};rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);"# = some false := by kernel_rfl

theorem bad_string : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=10;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,'10');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpGroups.Controls

#print axioms JsProof.Test262.RegExpGroups.Controls.bad_undefined
#print axioms JsProof.Test262.RegExpGroups.Controls.bad_null
#print axioms JsProof.Test262.RegExpGroups.Controls.bad_count
#print axioms JsProof.Test262.RegExpGroups.Controls.bad_string
