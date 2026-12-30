import Test262RegExpExecOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecOrder.Ordinary

private def rows (rev : List Char) (acc : Program) : List Char → Option Program
  | [] => do return ((← line (String.ofList rev.reverse)) :: acc).reverse
  | '\n' :: cs => do rows [] ((← line (String.ofList rev.reverse)) :: acc) cs
  | c :: cs => rows (c :: rev) acc cs

private def checked (s : String) : Option Bool := do
  let xs ← rows [] [] (bytes s)
  let p ← produced xs
  guard (permitted p)
  return check xs

theorem unbranded : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
assert.throws(TypeError,function(){exec.call(Object.create(/ok/));});"# = some true := by kernel_rfl
theorem not_callable : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/x/;
r.lastIndex={valueOf:{},toString:{}};
assert.throws(TypeError,function(){r.exec('xy');});"# = some true := by kernel_rfl
theorem stored : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/zz/;
obj={valueOf:function(){return 4;}};
r.lastIndex=obj;
res=r.exec('z');
assert.sameValue(res,null);
assert.sameValue(r.lastIndex,obj);"# = some true := by kernel_rfl
theorem signed : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/p/;
r.lastIndex=-0;
assert.sameValue(r.exec('q'),null);
assert.sameValue(r.lastIndex,-0);"# = some true := by kernel_rfl
theorem flow : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
called=false;
r=/z/;
obj=r.lastIndex={valueOf:function(){assert.sameValue(true,false,'poison');}};
try
{
res=r.exec({toString:null,valueOf:function(){assert.sameValue(called,false);called=true;throw 27;}});
throw new Error('no exception');
}
catch(e)
{
assert.sameValue(e,27);
}
assert.sameValue(called,true);
assert.sameValue(r.lastIndex,obj);"# = some true := by kernel_rfl
theorem apply_get : checked r#"function checkExec(description,regex,args,obj)
{
var lastIndex=obj.lastIndex;
var index=obj.index;
var input=obj.input;
var indexArray=obj.indexArray;
var res=regex.exec.apply(regex,args);
assert.sameValue(Array.isArray(res), true,description+' diagnostic for helper 0');
assert.sameValue(regex.lastIndex,lastIndex,description+' diagnostic for helper 1');
assert.sameValue(res.index,index,description+' diagnostic for helper 2');
assert.sameValue(res.input,input,description+' diagnostic for helper 3');
assert.sameValue(res.length,indexArray.length,description+' diagnostic for helper 4');
for(var i=0,sz=indexArray.length;i<sz;i++)
assert.sameValue(res[i],indexArray[i],description + '#' + i + ' element');
}
var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/p()?/g;
called=false;
checkExec('capture',r,[{toString:function(){called=true;return 'lp';}}],
{lastIndex:2,
index:1,
input:'lp',
indexArray:['p',undefined]});
assert.sameValue(called,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.unbranded
#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.not_callable
#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.stored
#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.signed
#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.flow
#print axioms JsProof.Test262.RegExpExecOrder.Ordinary.apply_get

end JsProof.Test262.RegExpExecOrder.Ordinary
