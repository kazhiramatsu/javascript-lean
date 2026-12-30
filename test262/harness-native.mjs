import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

import { Script } from "node:vm";
const cases = new Map([
  ["test/harness/nativeFunctionMatcher.js",{"sha256":"b1c6dc4ffdf6c215d8fadaa6be305f96ce1a7078f8e1c81ac14aa9ac1cbe9c18","kind":"matcher","probes":26,"profile":"harnessNative","yes":14,"no":12}],
]);

export function requireNativeHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("nativeFunctionMatcher.js")),
    "277e156a46d4f200e92c0f0d89aebbf5c6e94ca3eae8638f7802365819db0954");
}

function prepare(ctx,{path}) {
  assert.equal("validateNativeFunctionSource" in ctx,false,path);
  const read=new Script("validateNativeFunctionSource");
  const validator=read.runInContext(ctx,{timeout:1000});
  assert.equal(typeof validator,"function",path);
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(read.runInContext(ctx,{timeout:1000}),validator,path);
    for (const name of ["s","fail","unused"]) assert.equal(name in ctx,false,path);
  };
}
export const harnessNative=makeObserver(cases,prepare);

export function traceHarnessNative(ctx,script,path) {
  const {yes,no,probes}=cases.get(path);
  const finish=prepare(ctx,{path});
  const list=ctx.Array.prototype;
  const each=Object.getOwnPropertyDescriptor(list,"forEach");
  const syntax=Object.getOwnPropertyDescriptor(ctx,"SyntaxError");
  const groups=[],hits=[],errors=[];
  let active=null;
  const arrayProbe=new Proxy(each.value,{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(Array.isArray(self),true,path);
      assert.equal(Object.getPrototypeOf(self),list,path);
      const batch=groups.length;
      assert.ok(batch<2,path);
      assert.equal(self.length,batch===0?yes:no,path);
      const strings=[];
      groups.push(strings);
      const visit=new Proxy(args[0],{
        apply(callback,thisArg,parts) {
          const [s,i,receiver]=parts;
          assert.equal(parts.length,3,path);
          assert.equal(thisArg,undefined,path);
          assert.equal(i,strings.length,path);
          assert.equal(receiver,self,path);
          assert.equal(Object.hasOwn(self,i),true,path);
          assert.equal(self[i],s,path);
          assert.equal(typeof s,"string",path);
          assert.equal(active,null,path);
          strings.push(s);
          const count=errors.length;
          active={batch,i};
          try {
            const result=Reflect.apply(callback,thisArg,parts);
            assert.equal(result,undefined,path);
            assert.equal(errors.length-count,batch,path);
            hits.push(active);
            return result;
          } finally { active=null; }
        }
      });
      const result=Reflect.apply(fn,self,[visit]);
      assert.equal(result,undefined,path);
      assert.equal(strings.length,self.length,path);
      return result;
    }
  });
  const syntaxProbe=new Proxy(syntax.value,{
    construct(fn,args,target) {
      const err=Reflect.construct(fn,args,target);
      errors.push({err,site:active,arity:args.length});
      return err;
    }
  });
  try {
    Object.defineProperty(list,"forEach",{...each,value:arrayProbe});
    Object.defineProperty(ctx,"SyntaxError",{...syntax,value:syntaxProbe});
    finish(script.runInContext(ctx,{timeout:1000}));
  } finally {
    Object.defineProperty(ctx,"SyntaxError",syntax);
    Object.defineProperty(list,"forEach",each);
  }
  assert.equal(groups.length,2,path);
  assert.equal(sha256(JSON.stringify(groups)),
    "5f9ab277f45a9089686d63279fa12cc7acfa10d530ccd4434e4a2a934989bb33",path);
  assert.equal(hits.length,probes,path);
  assert.equal(errors.length,no,path);
  assert.equal(new Set(errors.map(r=>r.err)).size,no,path);
  for (const [index,{site,arity,err}] of errors.entries()) {
    assert.equal(site,hits[yes+index],path);
    assert.equal(arity,0,path);
    assert.equal(Object.getPrototypeOf(err),syntax.value.prototype,path);
    assert.equal(err.constructor,syntax.value,path);
  }
}
