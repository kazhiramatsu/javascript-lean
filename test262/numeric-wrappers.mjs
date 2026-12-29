import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T2.js",{"sha256":"7706fc341094a464a6a6238b7893918f9df5477500425b86b1524568e5e73933","kind":"float","probes":6,"profile":"numericWrappers","family":"direct","name":"parseFloat","calls":9,"boxes":0}],
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T4.js",{"sha256":"a48fc34ef5e24850ffdcfb39b1ac7dc9ffc0d3ff0477df4ffbc50bba5cb367f3","kind":"flags","probes":2,"profile":"numericWrappers","family":"Boolean","name":"parseFloat","calls":2,"boxes":2}],
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T5.js",{"sha256":"2a34392bd2fd069b5715b41dd322439018d67510181e4d18aa170d70addd5eb2","kind":"float","probes":4,"profile":"numericWrappers","family":"Number","name":"parseFloat","calls":7,"boxes":4}],
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T6.js",{"sha256":"5ae8dcf4e7e1f6b59d0e9cdc54dc71a949cc08ea393d69db26b120b7c3563733","kind":"float","probes":5,"profile":"numericWrappers","family":"String","name":"parseFloat","calls":8,"boxes":5}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T2.js",{"sha256":"d75bc32cb08e073fa2e90a7322093e65a3fa918e0edc0c5f871919c4ae6c15d6","kind":"integer","probes":4,"profile":"numericWrappers","family":"direct","name":"parseInt","calls":5,"boxes":0}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T4.js",{"sha256":"40c9868f58ceb9344dd5aa01f95ff1e824d515dba21305e544f784fa1b7f1dd2","kind":"flags","probes":2,"profile":"numericWrappers","family":"Boolean","name":"parseInt","calls":2,"boxes":2}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T5.js",{"sha256":"dcf257ae7ea5ad6e70cfd0988e0ae4b5fad53a60b45275b12654ec611eb1b0cf","kind":"integer","probes":3,"profile":"numericWrappers","family":"Number","name":"parseInt","calls":4,"boxes":3}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T6.js",{"sha256":"eff5f3b5334899887a17f4091fd2c88969478d7cf04b5775e7fa1da7cc767b99","kind":"integer","probes":4,"profile":"numericWrappers","family":"String","name":"parseInt","calls":5,"boxes":4}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T4.js",{"sha256":"b4008d69a5e7a1b7a37da1ed2296fff465cf962c81fd62fc466fc4446fa50f66","kind":"radix","probes":2,"profile":"numericWrappers","family":"Boolean","name":"parseInt","calls":3,"boxes":2}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T5.js",{"sha256":"ab1454ec859ce26f5cc2178b2766b2023069991e2f7e906f5710096a693cc9df","kind":"radix","probes":2,"profile":"numericWrappers","family":"Number","name":"parseInt","calls":4,"boxes":2}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T6.js",{"sha256":"ff35a312ec3ec785ca0787dec28793efd22e078b37e9c0b2c6aa0e11611eff53","kind":"radix","probes":2,"profile":"numericWrappers","family":"String","name":"parseInt","calls":4,"boxes":2}],
]);

const profile = "numericWrappers";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function plan({kind,family}) {
  const box=value=>family==="direct" ? value : {family,value};
  const string=family==="String";
  const rows=[];
  const add=(left,answer,right,cast=false)=>rows.push({left,answer,right,cast});
  if(kind==="flags") {
    add([box(true)],NaN);
    add([box(false)],NaN);
  } else if(kind==="float") {
    add([box(string ? "-1.1" : -1.1)],-1.1,["-1.1"]);
    add([box(string ? "Infinity" : Infinity)],Infinity,["Infinity"]);
    add([box(string ? "NaN" : NaN)],NaN,null,true);
    add([box(string ? ".01e+2" : 1)],1,[".01e+2"]);
    if(string) add([box("false")],NaN,null,true);
    if(family==="direct") {
      add([-0],0);
      // Nested 1 / parseFloat(-0) must see positive zero.
      add([-0],0);
    }
  } else if(kind==="integer") {
    add([box(string ? "-1" : -1)],-1,["-1"]);
    add([box(string ? "Infinity" : Infinity)],NaN,null,true);
    add([box(string ? "NaN" : NaN)],NaN,null,true);
    if(string) add([box("false")],NaN,null,true);
    if(family==="direct") add([-0],0);
  } else {
    assert.equal(kind,"radix");
    if(family==="Boolean") {
      add(["11",box(false)],11,["11",false]);
      add(["11",box(true)],NaN);
    } else {
      add(["11",box(string ? "2" : 2)],3,["11",2]);
      add(["11",box(string ? "Infinity" : Infinity)],11,["11",Infinity]);
    }
  }
  return rows;
}

function capture(ctx,path,spec,instrument) {
  const rows=plan(spec), expected=[], objects=new Set();
  const branches=spec.kind==="float";
  assert.equal(rows.length,spec.probes,path);
  function query(args,n) {
    const boxed=args.find(v=>typeof v==="object");
    if(boxed) expected.push({event:"new",...boxed});
    expected.push({event:"query",args,n,boxed});
  }
  for(const {left,right,answer,cast} of rows) {
    query(left,answer);
    if(cast) expected.push({event:"string"});
    if(right) query(right,answer);
    if(!branches) expected.push({event:"check"});
  }
  let next=0,pending,active,calls=0,checks=0,methods=0;
  const consume=event=>{
    const item=expected[next++];
    assert.equal(item?.event,event,path);
    return item;
  };
  function watch(holder,name,hooks) {
    const d=Object.getOwnPropertyDescriptor(holder,name);
    const proxy=new Proxy(d.value,hooks);
    Object.defineProperty(holder,name,{...d,value:proxy});
    return proxy;
  }
  if(instrument) {
    for(const family of ["Boolean","Number","String"]) {
      const proto=ctx[family].prototype, unwrap=proto.valueOf;
      const proxy=watch(ctx,family,{
        construct(fn,args,target) {
          const spec=consume("new");
          assert.equal(spec.family,family,path);
          assert.equal(target,proxy,path);
          assert.deepEqual([...args],[spec.value],path);
          assert.equal(pending,undefined,path);
          const fresh=Reflect.construct(fn,args,target);
          assert.equal(Object.getPrototypeOf(fresh),proto,path);
          assert.ok(!objects.has(fresh),path);
          objects.add(fresh);
          assert.equal(Reflect.apply(unwrap,fresh,[]),spec.value,path);
          pending={fresh,spec};
          return fresh;
        },
        apply(fn,self,args) {
          consume("string");
          assert.equal(family,"String",path);
          assert.deepEqual([...args],[NaN],path);
          const value=Reflect.apply(fn,self,args);
          assert.equal(value,"NaN",path);
          return value;
        }
      });
      for(const key of ["toString","valueOf"]) watch(proto,key,{apply(fn,self,args) {
        assert.ok(active,path);
        assert.equal(active.fresh,self,path);
        assert.equal(active.spec.family,family,path);
        assert.equal(key,spec.kind==="radix" ? "valueOf" : "toString",path);
        assert.equal(active.seen,false,path);
        active.seen=true;
        assert.equal(args.length,0,path);
        methods++;
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,key==="valueOf" ? active.spec.value : String(active.spec.value),path);
        return value;
      }});
    }
    watch(ctx,spec.name,{apply(fn,self,args) {
      const q=consume("query");
      assert.equal(args.length,q.args.length,path);
      assert.equal(Boolean(q.boxed),Boolean(pending),path);
      if(pending) {
        active={...pending,seen:false};
        pending=undefined;
      }
      q.args.forEach((v,i)=>assert.equal(args[i],v===q.boxed && active ? active.fresh : v,path));
      const y=Reflect.apply(fn,self,args);
      if(active) assert.equal(active.seen,true,path);
      active=undefined;
      calls++;
      assert.equal(y,q.n,path);
      return y;
    }});
  }
  watch(ctx.assert,"sameValue",{apply(fn,self,args) {
    assert.ok(!branches,path);
    if(instrument) consume("check");
    assert.equal(self,ctx.assert,path);
    const r=rows[checks++];
    assert.ok(r,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],r.cast ? "NaN" : r.answer,path);
    assert.equal(args[1],args[0],path);
    assert.equal(typeof args[2],"string",path);
    return Reflect.apply(fn,self,args);
  }});
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,branches ? 0 : spec.probes,path);
    if(instrument) {
      assert.equal(next,expected.length,path);
      assert.equal(calls,spec.calls,path);
      assert.equal(objects.size,spec.boxes,path);
      assert.equal(methods,spec.boxes,path);
      assert.equal(active,undefined,path);
      assert.equal(pending,undefined,path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericWrappers = makeObserver(cases,monitor);
