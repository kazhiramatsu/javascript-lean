import Test262RegExpExecOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecOrder.Wrong

private def rows (rev : List Char) (acc : Program) : List Char → Option Program
  | [] => do return ((← line (String.ofList rev.reverse)) :: acc).reverse
  | '\n' :: cs => do rows [] ((← line (String.ofList rev.reverse)) :: acc) cs
  | c :: cs => rows (c :: rev) acc cs

private def checked (s : String) : Option Bool := do
  let xs ← rows [] [] (bytes s)
  let p ← produced xs
  guard (permitted p)
  return check xs

theorem wrong_throw : checked r#"var exec=RegExp.prototype.exec;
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
assert.sameValue(e,6);
}
assert.sameValue(called,true);
assert.sameValue(r.lastIndex,obj);"# = some false := by kernel_rfl
theorem wrong_sign : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/q/g;
r.lastIndex=-0;
assert.sameValue(r.exec('tt'),null);
assert.sameValue(r.lastIndex,-0);"# = some false := by kernel_rfl
theorem wrong_input : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/p/;
assert.sameValue(r.exec('pq'),null);"# = some false := by kernel_rfl
theorem wrong_brand : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/p/;
assert.throws(TypeError,function(){r.exec('xy');});"# = some false := by kernel_rfl
theorem wrong_undefined : checked r#"function checkExec(description,regex,args,obj)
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
indexArray:['p','']});
assert.sameValue(called,true);"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"var exec=RegExp.prototype.exec;
var r,res,called,obj;
r=/t/;
obj={valueOf:function(){return 9;}};
r.lastIndex=obj;
assert.sameValue(r.lastIndex,9);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_throw
#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_sign
#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_input
#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_brand
#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_undefined
#print axioms JsProof.Test262.RegExpExecOrder.Wrong.wrong_identity

end JsProof.Test262.RegExpExecOrder.Wrong
