import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { monitorImmediateCalls } from "./atomic-immediate.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/false-for-timeout.js",{"sha256":"5ef2491773347fc9a89fe628e9229bc32184339544fb3b9cd876aabad101ca38","profile":"asyncAtomicImmediate","kind":"false64","probes":7}],
  ["test/built-ins/Atomics/waitAsync/bigint/negative-timeout.js",{"sha256":"c2ec5effe4e6ca60bb2abb2a15dfc25df43606f771cbca41a9f6f86c60fc8944","profile":"asyncAtomicImmediate","kind":"negative64","probes":2}],
  ["test/built-ins/Atomics/waitAsync/bigint/object-for-timeout.js",{"sha256":"a22b2a40952070a87718164d4a7de0aff40d24bf03ef753069ae6171e2704d03","profile":"asyncAtomicImmediate","kind":"objects64","probes":7}],
  ["test/built-ins/Atomics/waitAsync/bigint/value-not-equal.js",{"sha256":"992334b8086da70aee9608414e8d05b6927bed0cb98f5a1f8cb0bd30c3449670","profile":"asyncAtomicImmediate","kind":"store64","probes":3}],
  ["test/built-ins/Atomics/waitAsync/false-for-timeout.js",{"sha256":"cf0e79128f9ef3329ef3a8a5a28ed3e6620486713183153cc465cc1ebd645be0","profile":"asyncAtomicImmediate","kind":"false32","probes":7}],
  ["test/built-ins/Atomics/waitAsync/negative-timeout.js",{"sha256":"ce793307fdeced1e22c68f83da8d5534fa4e152e319d0edd136ea67a0b7c1cc1","profile":"asyncAtomicImmediate","kind":"negative32","probes":2}],
  ["test/built-ins/Atomics/waitAsync/object-for-timeout.js",{"sha256":"ac849bbf63d5f3b8e5e0509b6877b95cfc23673b38d0420280de59a8cbfab6b7","profile":"asyncAtomicImmediate","kind":"objects","probes":7}],
  ["test/built-ins/Atomics/waitAsync/value-not-equal.js",{"sha256":"4a50f2d4434217e0d2310905eadc2056b91b1cfbae955cc5e606ea91a634ee5e","profile":"asyncAtomicImmediate","kind":"store32","probes":3}],
]);

const helpers=new Map([...scripts,
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"]]);

export function asyncAtomicImmediateMetadata(row,profile,source,harness) {
  if (profile!=="asyncAtomicImmediate") return null;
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

function layout(kind) {
  const big=kind.endsWith("64"), expected=big ? 0n : 0;
  const base={big,size:4,cell:expected};
  if (kind.startsWith("store")) {
    const cell=big ? 42n : 42;
    return {...base,cell,steps:[{expected,output:"not-equal"}],
      values:[cell,"not-equal"],store:true};
  }
  const output="timed-out";
  if (kind.startsWith("negative")) {
    return {...base,steps:[{expected,timeout:-1,output}],values:[output]};
  }
  const rules=(kind==="objects" || kind==="objects64") ? [
    {expected,timeout:0,hook:"valueOf",output},
    {expected,timeout:"0",hook:"toString",output},
    {expected,timeout:0,hook:"toPrimitive",output}
  ] : [
    {expected,timeout:false,output},
    {expected,timeout:false,hook:"valueOf",output},
    {expected,timeout:false,hook:"toPrimitive",output}
  ];
  return {...base,steps:[...rules,...rules],prior:rules,values:rules.map(r=>r.output)};
}

// Callback wrappers are created inside the tested realm. A host-realm
// replacement could enqueue a reaction in a different microtask queue.
const install=new Script(`(() => {
  "use strict";
  const P=Promise, calls=[], resolutions=[], order=[], stores=[], waits=[], all=[];
  const record=(tag,list)=>({apply(fn,self,args) {
    const i=list.length;
    order.push(tag+i);
    const before=tag==="store" ? args[0][0] : undefined;
    const result=Reflect.apply(fn,self,args);
    list.push({self,args,result,before});
    return result;
  }});
  Atomics.store=new Proxy(Atomics.store,record("store",stores));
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
  return {P,ops:Atomics,done:$DONE,array:Array.prototype,calls,resolutions,order,stores,waits,all};
})()`,{filename:"async-atomic-immediate-observation.js"});

function checkArray(path,proto,values,xs) {
  assert.equal(Object.getPrototypeOf(xs),proto,path);
  assert.equal(xs.length,values.length,path);
  for (let i=0;i<xs.length;i++) {
    assert.ok(Object.hasOwn(xs,i),path);
    assert.equal(xs[i],values[i],path);
  }
}

function probes(path,checks,plan,spec) {
  checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
  for (const r of plan.prior ?? []) {
    const args=(plan.big ? "i64a, 0, 0n, " : "i32a, 0, 0, ")+(r.hook ?? "false");
    checks.same(r.output,'The value of Atomics.waitAsync('+args+').value is "'+r.output+'"');
  }
  for (const [i,v] of plan.values.entries()) {
    const subject=plan.values.length===1 ? "`outcome`" : "outcomes["+i+"]";
    const label=typeof v==="string" ? JSON.stringify(v) : plan.big ? "42n" : "42";
    checks.same(v,"The value of "+subject+" is "+label);
  }
  checks.finish(spec.probes);
}

export function monitorAsyncAtomicImmediate(ctx,path,spec) {
  assert.deepEqual(cases.get(path),spec,path);
  const checks=literalProbes(ctx,path), plan=layout(spec.kind);
  const complete=monitorImmediateCalls(ctx,path,plan);
  const {P,ops,done,array,calls,resolutions,order,stores,waits,all}=
    install.runInContext(ctx,{timeout:1000});
  return result => {
    complete();
    probes(path,checks,plan,spec);
    const n=plan.values.length, wanted=[];
    if (plan.store) wanted.push("store0");
    for (let i=0;i<plan.steps.length;i++) wanted.push("wait"+i);
    wanted.push("all");
    for (let i=0;i<n;i++) wanted.push("resolve"+i,"then"+i);
    wanted.push("aggregate","then"+n,"then"+(n+1));
    for (let i=0;i<n+2;i++) wanted.push("run"+i,"return"+i);
    assert.deepEqual([...order],wanted,path);
    assert.equal(stores.length,plan.store ? 1 : 0,path);
    assert.equal(waits.length,plan.steps.length,path);
    if (plan.store) {
      const s=stores[0];
      assert.equal(s.self,ops,path);
      assert.equal(s.args.length,3,path);
      assert.equal(s.args[0],waits[0].args[0],path);
      assert.equal(s.args[1],0,path);
      assert.equal(s.args[2],plan.cell,path);
      assert.equal(s.before,plan.big ? 0n : 0,path);
      assert.equal(s.result,plan.cell,path);
    }
    assert.equal(all.length,1,path);
    assert.equal(all[0].self,P,path);
    assert.equal(all[0].args.length,1,path);
    const input=all[0].args[0];
    checkArray(path,array,plan.values,input);
    const capabilities=new Set([all[0].result]);
    assert.equal(resolutions.length,n,path);
    assert.equal(calls.length,n+2,path);
    for (let i=0;i<n+2;i++) {
      const {self,args,result,invoked}=calls[i];
      capabilities.add(result);
      assert.equal(invoked.length,1,path);
      const r=invoked[0];
      assert.equal(r.j,0,path);
      assert.equal(r.xs.length,1,path);
      assert.equal(r.result,undefined,path);
      if (i<n) {
        const resolved=resolutions[i];
        assert.equal(resolved.self,P,path);
        assert.equal(resolved.args.length,1,path);
        assert.equal(resolved.args[0],plan.values[i],path);
        assert.equal(self,resolved.result,path);
        capabilities.add(self);
        assert.equal(args.length,2,path);
        assert.equal(typeof args[0],"function",path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[1],calls[0].args[1],path);
        assert.equal(r.xs[0],plan.values[i],path);
      } else if (i===n) {
        assert.equal(self,all[0].result,path);
        assert.equal(args.length,1,path);
        assert.notEqual(r.xs[0],input,path);
        checkArray(path,array,plan.values,r.xs[0]);
      } else {
        assert.equal(self,calls[n].result,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],done,path);
        assert.equal(args[1],done,path);
        assert.equal(r.xs[0],undefined,path);
      }
    }
    assert.equal(capabilities.size,2*n+3,path);
    for (const promise of capabilities) assert.equal(Object.getPrototypeOf(promise),P.prototype,path);
    assert.equal(result,calls[n+1].result,path);
  };
}
