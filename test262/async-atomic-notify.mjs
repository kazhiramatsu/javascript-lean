import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { setImmediate } from "node:timers/promises";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/undefined-for-timeout.js",{"sha256":"7897b990dcfcdddd91fd3214aa809b7b233cb24e03adafbccc814b9edef013f7","profile":"asyncAtomicNotify","kind":"all64","probes":5}],
  ["test/built-ins/Atomics/waitAsync/implicit-infinity-for-timeout.js",{"sha256":"9b4f6e19f803fc71ced02bc4552d03fc0b53b1620df2abcaee04d96bdc5b9660","profile":"asyncAtomicNotify","kind":"single","probes":2}],
  ["test/built-ins/Atomics/waitAsync/undefined-for-timeout.js",{"sha256":"622a73ebd0ac150e34db60884fd248a17465c354048b8517d4c9c75fa4172468","profile":"asyncAtomicNotify","kind":"all32","probes":5}],
]);

const helpers=new Map([...scripts,
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"]]);

export function asyncAtomicNotifyMetadata(row,profile,source,harness) {
  if (profile!=="asyncAtomicNotify") return null;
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

// Only for the waitAsync client. A foreground task can enqueue promise
// reactions into a VM context whose queue drains at Script boundaries.
// The cap is a watchdog. Passing always requires the actual callback,
// the ordinary completion checks and a further checkpoint.
const checkpoint=new Script("",{filename:"atomic-wait-checkpoint.js"});

export async function drainAtomicWait(ctx,reported) {
  let turns=0;
  do {
    if (++turns>1024) assert.fail("no async wait completion after 1024 host turns");
    await setImmediate();
    checkpoint.runInContext(ctx,{timeout:1000});
  } while (!reported());
  await setImmediate();
  checkpoint.runInContext(ctx,{timeout:1000});
}

// Callback wrappers are created inside the tested realm. A host-realm
// replacement could enqueue a reaction in a different microtask queue.
const install=new Script(`(() => {
  "use strict";
  const P=Promise, calls=[], resolutions=[], order=[], notified=[], waits=[], all=[], hooks=[];
  const record=(tag,list)=>({apply(fn,self,args) {
    const i=list.length;
    order.push(tag+i);
    const before=tag==="resolve" ? undefined : args[0][0];
    const key=i===2 ? "valueOf" : Symbol.toPrimitive;
    const target=args[3];
    const method=tag==="wait" && i>=2 ? target[key] : null;
    if (method) target[key]=new Proxy(method,{
      apply(hook,receiver,input) {
        order.push("hook"+i);
        const result=Reflect.apply(hook,receiver,input);
        hooks.push({receiver,input,result,key});
        return result;
      }
    });
    let result;
    try { result=Reflect.apply(fn,self,args); }
    finally { if (method) target[key]=method; }
    list.push({self,args,result,before});
    if (tag!=="resolve") order.push(tag+"End"+i);
    return result;
  }});
  Atomics.notify=new Proxy(Atomics.notify,record("notify",notified));
  Atomics.waitAsync=new Proxy(Atomics.waitAsync,record("wait",waits));
  P.resolve=new Proxy(P.resolve,record("resolve",resolutions));
  P.all=new Proxy(P.all,{
    apply(fn,self,args) {
      order.push("all");
      const result=Reflect.apply(fn,self,args);
      all.push({self,args,result});
      order.push("aggregate");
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
  return {P,ops:Atomics,done:$DONE,array:Array.prototype,calls,resolutions,order,notified,waits,all,hooks,
    plain:Object.prototype,sab:SharedArrayBuffer.prototype,
    i32:Int32Array.prototype, i64:BigInt64Array.prototype};
})()`,{filename:"async-atomic-notify-observation.js"});

function checkArray(path,proto,values,xs) {
  assert.equal(Object.getPrototypeOf(xs),proto,path);
  assert.equal(xs.length,values.length,path);
  for (let i=0;i<xs.length;i++) {
    assert.ok(Object.hasOwn(xs,i),path);
    assert.equal(xs[i],values[i],path);
  }
}

function inspectWaits(ctx,path,log,single,big,n) {
  const {waits,ops,plain,sab,i32,i64,hooks,notified}=log;
  const refs=single ? "[i32a,async,value]" :
    (big ? "[i64a,valueOf,toPrimitive]" : "[i32a,valueOf,toPrimitive]");
  const [view,second,third]=new Script(refs).runInContext(ctx,{timeout:1000});
  const zero=big ? 0n : 0;
  assert.equal(Object.getPrototypeOf(view),big ? i64 : i32,path);
  assert.equal(Object.getPrototypeOf(view.buffer),sab,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.buffer.byteLength,big ? 32 : 16,path);
  assert.equal(view.length,4,path);
  assert.deepEqual([...view],Array(4).fill(zero),path);
  assert.equal(waits.length,n,path);
  assert.equal(new Set(waits.map(w=>w.result)).size,n,path);
  assert.equal(hooks.length,single ? 0 : 2,path);
  for (let i=0;i<n;i++) {
    const {self,args,before,result}=waits[i];
    assert.equal(self,ops,path);
    assert.equal(before,zero,path);
    assert.equal(args.length,i===0 ? 3 : 4,path);
    assert.equal(args[0],view,path);
    assert.equal(args[1],0,path);
    assert.equal(args[2],zero,path);
    assert.equal(args[3],i===2 ? second : i===3 ? third : undefined,path);
    if (i>=2) {
      const hook=hooks[i-2];
      assert.equal(hook.receiver,args[3],path);
      assert.deepEqual([...hook.input],i===2 ? [] : ["number"],path);
      assert.equal(hook.key,i===2 ? "valueOf" : Symbol.toPrimitive,path);
      assert.equal(hook.result,undefined,path);
    }
    assert.equal(Object.getPrototypeOf(result),plain,path);
    assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
    for (const key of ["async","value"]) {
      const value=key==="async" ? true : result.value;
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
        {value,writable:true,enumerable:true,configurable:true},path);
    }
    if (single) {
      assert.equal(second,result.async,path);
      assert.equal(third,result.value,path);
    }
  }
  assert.equal(notified.length,1,path);
  const call=notified[0];
  assert.equal(call.self,ops,path);
  assert.equal(call.before,zero,path);
  assert.equal(call.args.length,2,path);
  assert.equal(call.args[0],view,path);
  assert.equal(call.args[1],0,path);
  assert.equal(call.result,n,path);
  return Array.from(waits,w=>w.result.value);
}

export function monitorAsyncAtomicNotify(ctx,path,spec) {
  assert.deepEqual(cases.get(path),spec,path);
  const checks=literalProbes(ctx,path);
  const single=spec.kind==="single", big=spec.kind==="all64", n=single ? 1 : 4;
  const log=install.runInContext(ctx,{timeout:1000});
  const {P,done,array,calls,resolutions,order,all}=log;
  return result => {
    assert.equal(result,n,path);
    const items=inspectWaits(ctx,path,log,single,big,n), wanted=[];
    const before=single ? 0 : n;
    for (let i=0;i<n;i++) {
      wanted.push("wait"+i);
      if (i>=2) wanted.push("hook"+i);
      wanted.push("waitEnd"+i);
    }
    const capabilities=new Set(items);
    assert.equal(all.length,single ? 0 : 1,path);
    if (!single) {
      wanted.push("all");
      for (let i=0;i<n;i++) wanted.push("resolve"+i,"then"+i);
      wanted.push("aggregate");
      assert.equal(all[0].self,P,path);
      assert.equal(all[0].args.length,1,path);
      checkArray(path,array,items,all[0].args[0]);
      capabilities.add(all[0].result);
    }
    wanted.push("then"+before,"then"+(before+1),"notify0","notifyEnd0");
    for (let i=0;i<before+2;i++) wanted.push("run"+i,"return"+i);
    assert.deepEqual([...order],wanted,path);
    assert.equal(resolutions.length,before,path);
    assert.equal(calls.length,before+2,path);
    for (let i=0;i<before+2;i++) {
      const {self,args,result,invoked}=calls[i];
      capabilities.add(result);
      assert.equal(invoked.length,1,path);
      const r=invoked[0];
      assert.equal(r.j,0,path);
      assert.equal(r.xs.length,1,path);
      assert.equal(r.result,undefined,path);
      assert.equal(typeof args[0],"function",path);
      if (i<before) {
        const resolve=resolutions[i];
        assert.equal(resolve.self,P,path);
        assert.equal(resolve.args.length,1,path);
        assert.equal(resolve.args[0],items[i],path);
        assert.equal(resolve.result,items[i],path);
        assert.equal(self,items[i],path);
        assert.equal(args.length,2,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[1],calls[0].args[1],path);
        assert.equal(r.xs[0],"ok",path);
      } else if (i===before) {
        if (single) {
          assert.equal(self,items[0],path);
          assert.equal(args.length,2,path);
          assert.equal(args[1],done,path);
          assert.equal(r.xs[0],"ok",path);
        } else {
          assert.equal(self,all[0].result,path);
          assert.equal(args.length,1,path);
          assert.notEqual(r.xs[0],all[0].args[0],path);
          checkArray(path,array,Array(n).fill("ok"),r.xs[0]);
        }
      } else {
        assert.equal(self,calls[before].result,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],done,path);
        assert.equal(args[1],done,path);
        assert.equal(r.xs[0],undefined,path);
      }
    }
    assert.equal(capabilities.size,single ? 3 : 2*n+3,path);
    for (const promise of capabilities) assert.equal(Object.getPrototypeOf(promise),P.prototype,path);
    checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    for (let i=0;i<n;i++) {
      const label=single ? "`result`" : "outcomes["+i+"]";
      checks.same("ok",'The value of '+label+' is "ok"');
    }
    checks.finish(spec.probes);
  };
}
