import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/returns-result-object-value-is-promise-resolves-to-ok.js",{"sha256":"9e8f704f386e0adaa5fe3c35f6560b45bb00bd19358f2dd30f7837586690a52c","profile":"asyncAtomicDeadline","kind":"finite","probes":5}],
]);

const helpers=new Map([...scripts,
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"]]);

export function asyncAtomicDeadlineMetadata(row,profile,source,harness) {
  if (profile!=="asyncAtomicDeadline") return null;
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(spec.profile,profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],[],[...helpers.keys()]],path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",path);
    assert.equal(sha256(body),digest,path);
  }
  return spec;
}

// Keep both handlers in the tested realm. The original script has no
// user-supplied hooks outside these two literal arrows.
const install=new Script(`(() => {
  "use strict";
  const order=[],calls=[],steps=[],proto=[];
  const P=Promise, receiver=Atomics, done=$DONE;
  let promise;
  for (const key of ["waitAsync","add","notify"]) {
    Atomics[key]=new Proxy(Atomics[key],{
      apply(fn,self,args) {
        order.push(key);
        const before=args[0][0];
        const result=Reflect.apply(fn,self,args);
        const after=args[0][0];
        if (key==="waitAsync") promise=result.value;
        steps.push({self,args,before,after,result});
        order.push(key+"End");
        return result;
      }
    });
  }
  Object.getPrototypeOf=new Proxy(Object.getPrototypeOf,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (promise && args[0]===promise) {
        order.push("prototype");
        proto.push({self,args,result});
      }
      return result;
    }
  });
  P.prototype.then=new Proxy(P.prototype.then,{
    apply(fn,self,args) {
      const i=calls.length;
      order.push("then"+i);
      const invoked=[];
      const handlers=args.map((callback,j)=>function(...xs) {
        order.push("run"+i);
        const result=Reflect.apply(callback,this,xs);
        invoked.push({j,xs,result});
        order.push("return"+i);
        return result;
      });
      const result=Reflect.apply(fn,self,handlers);
      calls.push({self,args,result,invoked});
      return result;
    }
  });
  return {P,receiver,done,order,calls,steps,proto,O:Object,
    sab:SharedArrayBuffer.prototype, i32:Int32Array.prototype};
})()`,{filename:"async-atomic-deadline-observation.js"});

const bindings=new Script("[i32a,async,value]");

export function monitorAsyncAtomicDeadline(ctx,path,spec) {
  assert.deepEqual(cases.get(path),spec,path);
  const checks=literalProbes(ctx,path);
  const {P,receiver,done,order,calls,steps,proto,O,sab,i32}=
    install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result,1,path);
    assert.deepEqual([...order],["waitAsync","waitAsyncEnd","prototype","then0","then1",
      "add","addEnd","notify","notifyEnd","run0","return0","run1","return1"],path);
    const [view,asyncFlag,value]=bindings.runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(view),i32,path);
    assert.equal(Object.getPrototypeOf(view.buffer),sab,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.buffer.byteLength,32,path);
    assert.deepEqual([...view],[1,0,0,0,0,0,0,0],path);
    assert.equal(steps.length,3,path);
    const [wait,add,notify]=steps;
    for (const e of steps) {
      assert.equal(e.self,receiver,path);
      assert.equal(e.args[0],view,path);
      assert.equal(e.args[1],0,path);
    }
    assert.deepEqual([...wait.args].slice(2),[0,1000],path);
    assert.deepEqual([wait.before,wait.after],[0,0],path);
    assert.deepEqual([...add.args].slice(2),[1],path);
    assert.deepEqual([add.before,add.result,add.after],[0,0,1],path);
    assert.deepEqual([...notify.args].slice(2),[1],path);
    assert.deepEqual([notify.before,notify.result,notify.after],[1,1,1],path);
    assert.equal(Object.getPrototypeOf(wait.result),O.prototype,path);
    assert.deepEqual(Reflect.ownKeys(wait.result),["async","value"],path);
    assert.equal(asyncFlag,true,path);
    for (const key of ["async","value"]) {
      const expected=key==="async" ? true : value;
      assert.deepEqual(Object.getOwnPropertyDescriptor(wait.result,key),
        {value:expected,writable:true,enumerable:true,configurable:true},path);
      assert.equal(wait.result[key],expected,path);
    }
    assert.equal(value instanceof P,true,path);
    assert.equal(wait.result instanceof P,false,path);
    assert.equal(proto.length,1,path);
    assert.equal(proto[0].self,O,path);
    assert.equal(proto[0].args.length,1,path);
    assert.equal(proto[0].args[0],value,path);
    assert.equal(proto[0].result,P.prototype,path);
    assert.equal(calls.length,2,path);
    const promises=new Set([value,calls[0].result,calls[1].result]);
    assert.equal(promises.size,3,path);
    for (const x of promises) assert.equal(Object.getPrototypeOf(x),P.prototype,path);
    for (let i=0;i<2;i++) {
      const {self,args,invoked}=calls[i];
      assert.equal(self,i===0 ? value : calls[0].result,path);
      assert.equal(args.length,i+1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(args[0].length,i===0 ? 1 : 0,path);
      assert.notEqual(args[0],done,path);
      if (i===1) assert.equal(args[1],done,path);
      assert.equal(invoked.length,1,path);
      const r=invoked[0];
      assert.equal(r.j,0,path);
      assert.equal(r.xs.length,1,path);
      assert.equal(r.xs[0],i===0 ? "ok" : undefined,path);
      assert.equal(r.result,undefined,path);
    }
    checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    checks.same(true,"The value of `async` is true");
    checks.truth("The result of evaluating `(value instanceof Promise)` is true");
    checks.same(P.prototype,"Object.getPrototypeOf(value) must return the value of Promise.prototype");
    checks.same("ok",'The value of `outcome` is "ok"');
    checks.finish(spec.probes);
  };
}
