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

theorem last_null : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);"# = some true := by kernel_rfl

theorem last_primitive : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=-12;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,-12);"# = some true := by kernel_rfl

theorem last_absent : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket=undefined;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,'xyz');"# = some true := by kernel_rfl

theorem last_object : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket={};rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);"# = some true := by kernel_rfl

theorem last_repeat : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,groups:bucket,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket={};rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,bucket);bucket=undefined;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,2);assert.sameValue(saved,'xyz');bucket=false;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,3);assert.sameValue(saved,bucket);bucket=null;rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,4);assert.sameValue(saved,bucket);"# = some true := by kernel_rfl

theorem last_omitted : checked r#"var bucket;var rx=/x/;rx.exec=function(){return {length:2,0:'xy',1:'z',index:0,};};var visits=0;var saved;var cb=function(){visits++;saved=arguments[arguments.length-1];};bucket={};rx[Symbol.replace]('xyz',cb);assert.sameValue(visits,1);assert.sameValue(saved,'xyz');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGroups.Controls

#print axioms JsProof.Test262.RegExpGroups.Controls.last_null
#print axioms JsProof.Test262.RegExpGroups.Controls.last_primitive
#print axioms JsProof.Test262.RegExpGroups.Controls.last_absent
#print axioms JsProof.Test262.RegExpGroups.Controls.last_object
#print axioms JsProof.Test262.RegExpGroups.Controls.last_repeat
#print axioms JsProof.Test262.RegExpGroups.Controls.last_omitted
