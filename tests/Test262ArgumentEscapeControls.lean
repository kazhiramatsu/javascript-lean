import Test262ArgumentEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentEscape.Controls

private def probe (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let p ← parse ts
  return check p

theorem full_loop : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(1,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some true := by kernel_rfl

theorem first_failure : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(2,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some false := by kernel_rfl

theorem last_failure : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(1,2,7)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some false := by kernel_rfl

theorem skips_first : probe r#"function give(){return arguments;}
for(var k=1;k<3;k++){
  if(give(7,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some true := by kernel_rfl

theorem condition_exits : probe r#"function give(){return arguments;}
for(var k=0;k<2;k++){
  if(give(1,2,7)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some true := by kernel_rfl

theorem missing_index : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(1,2)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = some false := by kernel_rfl

theorem retained : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some true := by kernel_rfl

theorem wrong_length : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==1)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some false := by kernel_rfl

theorem wrong_index : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[0]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some false := by kernel_rfl

theorem wrong_value : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==0)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some false := by kernel_rfl

theorem removed_other : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[0]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some false := by kernel_rfl

theorem other_distinct : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[0]!==true)throw new Test262Error("delete");
if(obj[1]===3)throw new Test262Error("cached");"# = some true := by kernel_rfl

theorem hole : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(1);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = some true := by kernel_rfl

theorem retained_other : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[0]===3)throw new Test262Error("cached");"# = some false := by kernel_rfl

theorem split_return : probe r#"function give(){return
arguments;}
for(var k=0;k<3;k++){
  if(give(1,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem split_postfix : probe r#"function give(){return arguments;}
for(var k=0;k<3;k/*
*/++){
  if(give(1,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem split_throw : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw
new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = none := by kernel_rfl

theorem wrong_binding : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=obj;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = none := by kernel_rfl

theorem incomplete : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4||true)throw new Test262Error("cached");"# = none := by kernel_rfl

theorem shadowed : probe r#"var tag="p";
function arguments(){this.constructor.prototype.arguments=tag;return arguments;}
if((new arguments(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new arguments(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new arguments(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");"# = none := by kernel_rfl

theorem unresolved : probe r#"function give(){return arguments;}
for(var k=0;other<3;k++){
  if(give(1,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem extra_statement : probe r#"var tag="p";
function Build(){this.constructor.prototype.arguments=tag;return arguments;}
if((new Build(1,2)).length!==2)throw new Test262Error("size "+tag+"!");
if((new Build(0,9))[1]!==9)throw new Test262Error("item "+tag+"!");
var obj=new Build(3,4);
if(delete obj[1]!==true)throw new Test262Error("delete");
if(obj[1]===4)throw new Test262Error("cached");
throw 0;"# = none := by kernel_rfl

theorem issuer : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(1,2,3)[k] !== (k+1)) throw new Other("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem postfix_target : probe r#"function give(){return arguments;}
for(var k=0;k<3;give++){
  if(give(1,2,3)[k] !== (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem non_strict_comparison : probe r#"function give(){return arguments;}
for(var k=0;k<3;k++){
  if(give(1,2,3)[k] != (k+1)) throw new Test262Error("bad "+k+" at "+k+" expected "+(k+1));
}"# = none := by kernel_rfl

theorem empty_loop_rejected (n : Nat) (ns : List Nat) :
    check (.loop ⟨n,n,ns⟩) = false := by
  simp only [check,inMode,Loop.run,Nat.lt_irrefl,decide_false,Bool.false_and]

end JsProof.Test262.ArgumentEscape.Controls

#print axioms JsProof.Test262.ArgumentEscape.Controls.full_loop
#print axioms JsProof.Test262.ArgumentEscape.Controls.first_failure
#print axioms JsProof.Test262.ArgumentEscape.Controls.last_failure
#print axioms JsProof.Test262.ArgumentEscape.Controls.skips_first
#print axioms JsProof.Test262.ArgumentEscape.Controls.condition_exits
#print axioms JsProof.Test262.ArgumentEscape.Controls.missing_index
#print axioms JsProof.Test262.ArgumentEscape.Controls.retained
#print axioms JsProof.Test262.ArgumentEscape.Controls.wrong_length
#print axioms JsProof.Test262.ArgumentEscape.Controls.wrong_index
#print axioms JsProof.Test262.ArgumentEscape.Controls.wrong_value
#print axioms JsProof.Test262.ArgumentEscape.Controls.removed_other
#print axioms JsProof.Test262.ArgumentEscape.Controls.other_distinct
#print axioms JsProof.Test262.ArgumentEscape.Controls.hole
#print axioms JsProof.Test262.ArgumentEscape.Controls.retained_other
#print axioms JsProof.Test262.ArgumentEscape.Controls.split_return
#print axioms JsProof.Test262.ArgumentEscape.Controls.split_postfix
#print axioms JsProof.Test262.ArgumentEscape.Controls.split_throw
#print axioms JsProof.Test262.ArgumentEscape.Controls.wrong_binding
#print axioms JsProof.Test262.ArgumentEscape.Controls.incomplete
#print axioms JsProof.Test262.ArgumentEscape.Controls.shadowed
#print axioms JsProof.Test262.ArgumentEscape.Controls.unresolved
#print axioms JsProof.Test262.ArgumentEscape.Controls.extra_statement
#print axioms JsProof.Test262.ArgumentEscape.Controls.issuer
#print axioms JsProof.Test262.ArgumentEscape.Controls.postfix_target
#print axioms JsProof.Test262.ArgumentEscape.Controls.non_strict_comparison
#print axioms JsProof.Test262.ArgumentEscape.Controls.empty_loop_rejected
