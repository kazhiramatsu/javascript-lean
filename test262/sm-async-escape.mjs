import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/async-contains-unicode-escape.js",{"sha256":"9435eabd93e8772a5565dc8281392a936c4d11795f35cffb74403b1e5c7ec970","kind":"escaped","probes":16,"profile":"smAsyncEscape","dynamic":true,"throws":12,"normal":4,"replacements":20}],
]);

const permitted=pinned(cases,new Map([["smAsyncEscape",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smAsyncEscape") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

const templates=["### function f() {}","var x = ### function f() {}"];
for (const form of ["x","()","(y)"]) templates.push("### "+form+" => {};","var x = ### "+form+" => {}");
templates.push("({ ### x() {} })",templates[1]);
const expected=templates.flatMap(s=>["async","\\u0061sync"].map(v=>[s,v,s.replace("###",v)]));

function inspect(ctx,path) {
  const evalRef=ctx.eval;
  const globals=["test","async","obj","z","w"];
  const locals=["code","unescaped","escaped","f","x","y"];
  for(const x of [...globals,...locals]) assert.equal(x in ctx,false,path);
  const fn=ctx.Function.prototype;
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evalRef,path);
    for(const x of locals) assert.equal(x in ctx,false,path);
    bindings(ctx,path,globals,new Map(globals.map(x=>[x,ctx[x]])));
    assert.equal(ctx.z,42,path);
    const method=ctx.obj.async;
    assert.equal(typeof method,"function",path);
    assert.equal(Object.getPrototypeOf(method),fn,path);
    assert.equal(method.name,"async",path);
    assert.equal(Object.hasOwn(method,"prototype"),false,path);
    assert.equal(typeof ctx.async,"function",path);
    assert.equal(Object.getPrototypeOf(ctx.async),fn,path);
    assert.equal(ctx.async.name,"async",path);
    assert.equal(ctx.async.prototype.constructor,ctx.async,path);
    assert.equal(typeof ctx.w,"function",path);
    assert.equal(ctx.w.name,"w",path);
    assert.equal(ctx.w.length,1,path);
    assert.equal(Object.hasOwn(ctx.w,"prototype"),false,path);
    const proto=Object.getPrototypeOf(ctx.w);
    assert.equal(proto.constructor.name,"AsyncFunction",path);
    assert.equal(Object.getPrototypeOf(proto),fn,path);
    assert.equal(new Set([ctx.test,method,ctx.async,ctx.w]).size,4,path);
  };
}

function replacements(ctx,path,spec) {
  const proto=ctx.String.prototype;
  const intrinsic=proto.replace;
  let calls=0;
  proto.replace=new Proxy(intrinsic,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if(args[0]==="###") {
        assert.ok(calls<expected.length,path);
        const [code,value,text]=expected[calls++];
        assert.equal(self,code,path);
        assert.equal(args.length,2,path);
        assert.equal(args[1],value,path);
        assert.equal(result,text,path);
      }
      return result;
    }
  });
  return ()=>{
    proto.replace=intrinsic;
    assert.equal(calls,expected.length,path);
    assert.equal(calls,spec.replacements,path);
  };
}

export const smAsyncEscape=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const done=inspect(ctx,row.path);
  return result=>{
    done(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const finished=inspect(fresh,row.path);
      const pairs=replacements(fresh,row.path,spec);
      const errors=traceSyntaxErrors(fresh,row.path,Array(spec.throws).fill(null));
      const values=[0,1,42,"function"];
      assert.equal(spec.normal,values.length,row.path);
      assert.equal(spec.probes,spec.normal+spec.throws,row.path);
      const checks=sameChecks(fresh,row.path,values.map(v=>[v,v]));
      return answer=>{finished(answer);pairs();errors();checks();};
    });
  };
});
