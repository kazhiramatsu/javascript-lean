import Test262Reflexivity
import Test262WriteCorrect

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write.Controls

-- A false result here requires successful lexing and parsing. Node
-- also runs the same sources with the corresponding Script modes.
def checked (modes : Modes) (helpers : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  return p.all modes helpers

theorem duplicate : checked .both false r#"var x=0; var x; [x,x]=[1,4]; assert.sameValue(x,4);"# = some true := by kernel_rfl

theorem duplicate_wrong : checked .both false r#"var x=0; var x; [x,x]=[1,4]; assert.sameValue(x,1);"# = some false := by kernel_rfl

theorem preserve : checked .both false r#"var x=5; var x; []=[]; assert.sameValue(x,5);"# = some true := by kernel_rfl

theorem preserve_wrong : checked .both false r#"var x=5; var x; []=[]; assert.sameValue(x,undefined);"# = some false := by kernel_rfl

theorem hoist : checked .both false r#"var x=y; var y=9; []=[]; assert.sameValue(x,undefined);"# = some true := by kernel_rfl

theorem hoist_wrong : checked .both false r#"var x=y; var y=9; []=[]; assert.sameValue(x,9);"# = some false := by kernel_rfl

theorem identity : checked .both false r#"var a=[3]; var x,result; result=[x]=a; assert.sameValue(result,a); assert.sameValue(x,3);"# = some true := by kernel_rfl

theorem identity_wrong : checked .both false r#"var a=[3]; var x,result; result=[x]=a; assert.notSameValue(result,a); assert.sameValue(x,3);"# = some false := by kernel_rfl

theorem same_reference : checked .both false r#"var x; var a={}; [x]=[a]; assert.sameValue(x,a);"# = some true := by kernel_rfl

theorem same_reference_wrong : checked .both false r#"var x; var a={}; [x]=[a]; assert.notSameValue(x,a);"# = some false := by kernel_rfl

theorem order : checked .both false r#"var x=0,y,z; [y=x+=1,z=x*=3]=[]; assert.sameValue(z,3); assert.sameValue(x,3);"# = some true := by kernel_rfl

theorem order_wrong : checked .both false r#"var x=0,y,z; [y=x+=1,z=x*=3]=[]; assert.sameValue(z,1); assert.sameValue(x,3);"# = some false := by kernel_rfl

theorem skip : checked .both false r#"var a=false,x; [x=a=true]=[null]; assert.sameValue(a,false);"# = some true := by kernel_rfl

theorem skip_wrong : checked .both false r#"var a=false,x; [x=a=true]=[null]; assert.sameValue(a,true);"# = some false := by kernel_rfl

theorem setter : checked .both false r#"var seen; var obj={get k(){throw new RangeError();},set k(v){seen=v;}}; [obj.k]=[5]; assert.sameValue(seen,5);"# = some true := by kernel_rfl

theorem setter_wrong : checked .both false r#"var seen; var obj={get k(){throw new RangeError();},set k(v){seen=v;}}; [obj.k]=[5]; assert.sameValue(seen,undefined);"# = some false := by kernel_rfl

theorem property_default : checked .both false r#"var x={}; var v; v=[x.k=7]=[]; assert.sameValue(x.k,7);"# = some true := by kernel_rfl

theorem property_default_wrong : checked .both false r#"var x={}; var v; v=[x.k=7]=[]; assert.sameValue(x.k,undefined);"# = some false := by kernel_rfl

theorem setter_default : checked .both false r#"var seen; [{get k(){throw new Test262Error();},set k(v){seen=v;}}.k=12]=[]; assert.sameValue(seen,12);"# = some true := by kernel_rfl

theorem setter_default_wrong : checked .both false r#"var seen; [{get k(){throw new Test262Error();},set k(v){seen=v;}}.k=12]=[]; assert.sameValue(seen,undefined);"# = some false := by kernel_rfl

theorem setter_abrupt : checked .both false r#"var x={set k(v){throw new TypeError();}}; assert.throws(TypeError,function(){[x.k]=[8];});"# = some true := by kernel_rfl

theorem setter_abrupt_wrong : checked .both false r#"var x={set k(v){throw new TypeError();}}; assert.throws(RangeError,function(){[x.k]=[8];});"# = some false := by kernel_rfl

theorem readonly : checked .both true r#"var x={}; Object.defineProperty(x,'a',{value:4,writable:false,enumerable:true}); var y; 0,{...y}=x; verifyProperty(y,'a',{enumerable:true,writable:true,configurable:true,value:4});"# = some true := by kernel_rfl

theorem readonly_wrong : checked .both true r#"var x={}; Object.defineProperty(x,'a',{value:4,writable:false,enumerable:true}); var y; 0,{...y}=x; verifyProperty(y,'a',{enumerable:true,writable:true,configurable:true,value:2});"# = some false := by kernel_rfl

theorem tdz : checked .both false r#"assert.throws(ReferenceError,function(){[x]=[1];}); let x;"# = some true := by kernel_rfl

theorem tdz_wrong : checked .both false r#"assert.throws(TypeError,function(){[x]=[1];}); let x;"# = some false := by kernel_rfl

theorem constant : checked .both false r#"const k=6; var f=false; assert.throws(TypeError,function(){[k=f=true]=[];}); assert.sameValue(f,true); assert.sameValue(k,6);"# = some true := by kernel_rfl

theorem constant_wrong : checked .both false r#"const k=6; var f=false; assert.throws(TypeError,function(){[k=f=true]=[];}); assert.sameValue(f,false); assert.sameValue(k,6);"# = some false := by kernel_rfl

theorem early_error : checked .both false r#"var x=7; var n=0; function stop(){n+=1; throw new RangeError();} assert.throws(RangeError,function(){[x=stop()]=[];}); assert.sameValue(n,1); assert.sameValue(x,7);"# = some true := by kernel_rfl

theorem early_error_wrong : checked .both false r#"var x=7; var n=0; function stop(){n+=1; throw new RangeError();} assert.throws(RangeError,function(){[x=stop()]=[];}); assert.sameValue(n,0); assert.sameValue(x,7);"# = some false := by kernel_rfl

theorem failed_rhs : checked .both false r#"var x=7; function stop(){throw new RangeError();} assert.throws(RangeError,function(){[x]=stop();}); assert.sameValue(x,7);"# = some true := by kernel_rfl

theorem failed_rhs_wrong : checked .both false r#"var x=7; function stop(){throw new RangeError();} assert.throws(RangeError,function(){[x]=stop();}); assert.sameValue(x,undefined);"# = some false := by kernel_rfl

theorem sequence : checked .both false r#"var x,n=0; for([x] of [[1],[2],[3]]){n+=1;} assert.sameValue(n,3); assert.sameValue(x,3);"# = some true := by kernel_rfl

theorem sequence_wrong : checked .both false r#"var x,n=0; for([x] of [[1],[2],[3]]){n+=1;} assert.sameValue(n,3); assert.sameValue(x,1);"# = some false := by kernel_rfl

theorem for_break : checked .both false r#"const x=0; var n=0; assert.throws(TypeError,function(){for([x] of [[1]]){n+=1;}}); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem for_break_wrong : checked .both false r#"const x=0; var n=0; assert.throws(TypeError,function(){for([x] of [[1]]){n+=1;}}); assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem computed : checked .both false r#"var key='x',v,r; 0,{[key]:v,...r}={x:3,y:5}; assert.sameValue(v,3); assert.sameValue(r.x,undefined); assert.sameValue(r.y,5);"# = some true := by kernel_rfl

theorem computed_wrong : checked .both false r#"var key='x',v,r; 0,{[key]:v,...r}={x:3,y:5}; assert.sameValue(v,3); assert.sameValue(r.x,3); assert.sameValue(r.y,5);"# = some false := by kernel_rfl

theorem deletion : checked .both true r#"var r; 0,{...r}={x:2}; verifyProperty(r,'x',{enumerable:true,writable:true,configurable:true,value:2}); assert.sameValue(r.x,undefined);"# = some true := by kernel_rfl

theorem deletion_wrong : checked .both true r#"var r; 0,{...r}={x:2}; verifyProperty(r,'x',{enumerable:true,writable:true,configurable:true,value:2}); assert.sameValue(r.x,2);"# = some false := by kernel_rfl

theorem name : checked .both true r#"var cb; [cb=function(){}]=[]; verifyProperty(cb,'name',{enumerable:false,writable:false,configurable:true,value:'cb'}); assert.sameValue(cb.name,'');"# = some true := by kernel_rfl

theorem name_wrong : checked .both true r#"var cb; [cb=function(){}]=[]; verifyProperty(cb,'name',{enumerable:false,writable:false,configurable:true,value:'fn'}); assert.sameValue(cb.name,'');"# = some false := by kernel_rfl

theorem units : checked .both false r#"var r; 0,{...r}='js'; assert.sameValue(r['0'],'j'); assert.sameValue(r['1'],'s');"# = some true := by kernel_rfl

theorem units_wrong : checked .both false r#"var r; 0,{...r}='js'; assert.sameValue(r['0'],'j'); assert.sameValue(r['1'],'j');"# = some false := by kernel_rfl

theorem precomputed : checked .both false r#"var i=0,v; var a=[6,4]; 0,{[++i]:v}=a; assert.sameValue(v,4); assert.sameValue(i,1);"# = some true := by kernel_rfl

theorem precomputed_wrong : checked .both false r#"var i=0,v; var a=[6,4]; 0,{[++i]:v}=a; assert.sameValue(v,6); assert.sameValue(i,1);"# = some false := by kernel_rfl

theorem fresh_array : checked .both false r#"var x; var a=[6,4]; [...x]=a; assert.notSameValue(x,a); assert.compareArray(x,[6,4]);"# = some true := by kernel_rfl

theorem fresh_array_wrong : checked .both false r#"var x; var a=[6,4]; [...x]=a; assert.notSameValue(x,a); assert.compareArray(x,[4,6]);"# = some false := by kernel_rfl

theorem generator : checked .both false r#"var n=0; var g=function*(){n+=1;yield;n+=1;yield;}; var iter=g(); [,]=iter; iter.next(); assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem generator_wrong : checked .both false r#"var n=0; var g=function*(){n+=1;yield;n+=1;yield;}; var iter=g(); [,]=iter; iter.next(); assert.sameValue(n,2);"# = some false := by kernel_rfl

theorem close : checked .both false r#"var n=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){n+=1;return {};}};}; var x; assert.throws(ReferenceError,function(){[x=absent]=it;}); assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem close_wrong : checked .both false r#"var n=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){n+=1;return {};}};}; var x; assert.throws(ReferenceError,function(){[x=absent]=it;}); assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem strict_missing : checked .strict false r#"assert.throws(ReferenceError,function(){[missing]=[1];});"# = some true := by kernel_rfl

theorem loose_no_error : checked .sloppy false r#"assert.throws(ReferenceError,function(){[missing]=[1];});"# = some false := by kernel_rfl

theorem loose_creates : checked .sloppy false r#"[missing]=[3]; assert.sameValue(missing,3);"# = some true := by kernel_rfl

theorem loose_wrong_value : checked .sloppy false r#"[missing]=[3]; assert.sameValue(missing,4);"# = some false := by kernel_rfl

theorem sloppy_yield : checked .sloppy false r#"var yield=12,x; [x=yield]=[]; assert.sameValue(x,12);"# = some true := by kernel_rfl

theorem sloppy_arguments : checked .sloppy false r#"var eval,arguments; [arguments,eval]=[4,5]; assert.sameValue(arguments,4); assert.sameValue(eval,5);"# = some true := by kernel_rfl

theorem strict_fixed : checked .strict false r#"var x={}; Object.defineProperty(x,'a',{value:4,writable:false,enumerable:true}); assert.throws(TypeError,function(){[x.a]=[5];}); assert.sameValue(x.a,4);"# = some true := by kernel_rfl

theorem sloppy_fixed : checked .sloppy false r#"var x={}; Object.defineProperty(x,'a',{value:4,writable:false,enumerable:true}); [x.a]=[5]; assert.sameValue(x.a,4);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.Destructuring.Write.Controls.duplicate
#print axioms JsProof.Test262.Destructuring.Write.Controls.duplicate_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.preserve
#print axioms JsProof.Test262.Destructuring.Write.Controls.preserve_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.hoist
#print axioms JsProof.Test262.Destructuring.Write.Controls.hoist_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.identity
#print axioms JsProof.Test262.Destructuring.Write.Controls.identity_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.same_reference
#print axioms JsProof.Test262.Destructuring.Write.Controls.same_reference_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.order
#print axioms JsProof.Test262.Destructuring.Write.Controls.order_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.skip
#print axioms JsProof.Test262.Destructuring.Write.Controls.skip_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.property_default
#print axioms JsProof.Test262.Destructuring.Write.Controls.property_default_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter_default
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter_default_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter_abrupt
#print axioms JsProof.Test262.Destructuring.Write.Controls.setter_abrupt_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.readonly
#print axioms JsProof.Test262.Destructuring.Write.Controls.readonly_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.tdz
#print axioms JsProof.Test262.Destructuring.Write.Controls.tdz_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.constant
#print axioms JsProof.Test262.Destructuring.Write.Controls.constant_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.early_error
#print axioms JsProof.Test262.Destructuring.Write.Controls.early_error_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.failed_rhs
#print axioms JsProof.Test262.Destructuring.Write.Controls.failed_rhs_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.sequence
#print axioms JsProof.Test262.Destructuring.Write.Controls.sequence_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.for_break
#print axioms JsProof.Test262.Destructuring.Write.Controls.for_break_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.computed
#print axioms JsProof.Test262.Destructuring.Write.Controls.computed_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.deletion
#print axioms JsProof.Test262.Destructuring.Write.Controls.deletion_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.name
#print axioms JsProof.Test262.Destructuring.Write.Controls.name_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.units
#print axioms JsProof.Test262.Destructuring.Write.Controls.units_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.precomputed
#print axioms JsProof.Test262.Destructuring.Write.Controls.precomputed_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.fresh_array
#print axioms JsProof.Test262.Destructuring.Write.Controls.fresh_array_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.generator
#print axioms JsProof.Test262.Destructuring.Write.Controls.generator_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.close
#print axioms JsProof.Test262.Destructuring.Write.Controls.close_wrong
#print axioms JsProof.Test262.Destructuring.Write.Controls.strict_missing
#print axioms JsProof.Test262.Destructuring.Write.Controls.loose_no_error
#print axioms JsProof.Test262.Destructuring.Write.Controls.loose_creates
#print axioms JsProof.Test262.Destructuring.Write.Controls.loose_wrong_value
#print axioms JsProof.Test262.Destructuring.Write.Controls.sloppy_yield
#print axioms JsProof.Test262.Destructuring.Write.Controls.sloppy_arguments
#print axioms JsProof.Test262.Destructuring.Write.Controls.strict_fixed
#print axioms JsProof.Test262.Destructuring.Write.Controls.sloppy_fixed

end JsProof.Test262.Destructuring.Write.Controls
