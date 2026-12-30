import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/constructor.js",{"sha256":"661fcd42bcf97408f30c7ce430adf8a2d48254ed0f7a10e0bec42201d03c251e","kind":"constructor","probes":13,"profile":"smAsyncConstruct","dynamic":true}],
]);

const permitted=pinned(cases,new Map([["smAsyncConstruct",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smAsyncConstruct") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}

const variables=["f1","AsyncFunction","AsyncFunctionPrototype","f2","f3","f4"];
const own=Object.getOwnPropertyDescriptor;
const parent=Object.getPrototypeOf;
const hidden=(value,configurable=true)=>({value,writable:false,enumerable:false,configurable});

function check(ctx,path) {
  const ctorParent=ctx.Function;
  const protoParent=ctx.Function.prototype;
  const intrinsic=ctx.Object.getPrototypeOf;
  for(const name of variables) assert.equal(name in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.Object.getPrototypeOf,intrinsic,path);
    bindings(ctx,path,variables,new Map(variables.map(name=>[name,ctx[name]])));
    const ctor=ctx.AsyncFunction;
    const proto=ctx.AsyncFunctionPrototype;
    assert.equal(typeof ctor,"function",path);
    assert.equal(typeof proto,"object",path);
    assert.equal(parent(ctor),ctorParent,path);
    assert.equal(parent(proto),protoParent,path);
    assert.deepEqual(own(ctor,"name"),hidden("AsyncFunction"),path);
    assert.deepEqual(own(ctor,"length"),hidden(1),path);
    assert.deepEqual(own(ctor,"prototype"),hidden(proto,false),path);
    assert.deepEqual(own(proto,"constructor"),hidden(ctor),path);
    const expected=[["AsyncFunction","AsyncFunction"],[1,1],[proto,proto],[ctor,ctor]];
    const seen=new Set([ctor,proto]);
    for(const name of ["f1","f2","f3","f4"]) {
      const f=ctx[name];
      const n=name==="f4"?3:0;
      assert.equal(typeof f,"function",path);
      assert.equal(parent(f),proto,path);
      assert.equal(f.constructor,ctor,path);
      assert.equal(own(f,"constructor"),undefined,path);
      assert.equal(own(f,"prototype"),undefined,path);
      assert.deepEqual(own(f,"name"),hidden(name==="f1"?name:"anonymous"),path);
      assert.deepEqual(own(f,"length"),hidden(n),path);
      seen.add(f);
      if(name!=="f1") expected.push([ctor,ctor],[n,n],[proto,proto]);
    }
    assert.equal(seen.size,6,path);
    return expected;
  };
}

export const smAsyncConstruct=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const finish=check(ctx,row.path);
  return result=>{
    finish(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const done=check(fresh,row.path);
      const visited=[];
      fresh.assert.sameValue=new Proxy(fresh.assert.sameValue,{
        apply(fn,self,args) {
          visited.push([...args]);
          return Reflect.apply(fn,self,args);
        }
      });
      return answer=>{
        const checks=done(answer);
        assert.equal(checks.length,spec.probes,row.path);
        assert.equal(visited.length,checks.length,row.path);
        for(const [i,args] of visited.entries()) {
          assert.equal(args.length,2,row.path);
          assert.equal(args[0],checks[i][0],row.path);
          assert.equal(args[1],checks[i][1],row.path);
        }
      };
    });
  };
});
