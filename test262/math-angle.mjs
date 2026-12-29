import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/atan2/S15.8.2.5_A14.js",{"sha256":"09f75c981028909515f0c207b754791ff2fdc5a9a422cd765294cf29587ceeff","kind":"varyY","probes":3,"profile":"mathAngle","negative":false}],
  ["test/built-ins/Math/atan2/S15.8.2.5_A16.js",{"sha256":"13cf34f1f4e1c420fefa43253a62701a7c7c5ee3067c79ce010ae1cd365c4715","kind":"varyY","probes":3,"profile":"mathAngle","negative":true}],
  ["test/built-ins/Math/atan2/S15.8.2.5_A4.js",{"sha256":"f5d91776ce8bbeec529d61fd6c853337e891b38b603cc5f33a7ba93ae5eaafde","kind":"varyX","probes":3,"profile":"mathAngle","negative":false}],
  ["test/built-ins/Math/atan2/S15.8.2.5_A8.js",{"sha256":"dbd82f45514ad35d53fa3db4b344c10fa6004104711faeea36b9095c980cf41a","kind":"varyX","probes":3,"profile":"mathAngle","negative":true}],
]);

const profile = "mathAngle";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,{kind,negative,probes},instrument) {
  const varyingY = kind==="varyY";
  const sign = negative ? -1 : 1, zero = sign*0;
  const samples = varyingY ? [1e-15,1,Number.MAX_VALUE].map(x=>sign*x) : [1e-15,1,Infinity];
  const fixed = varyingY?Infinity:zero;
  const method = ctx.Math;
  const proto = ctx.Array.prototype;
  const edits = [], reads = [];
  let current, calls = 0, checks = 0, active = true;
  if (instrument) {
    const descriptor = Object.getOwnPropertyDescriptor(ctx,"Array");
    Object.defineProperty(ctx,"Array",{...descriptor,value:new Proxy(descriptor.value,{
      construct(fn,args,target) {
        assert.equal(args.length,0,path);
        assert.equal(current,undefined,path);
        current = new Proxy(Reflect.construct(fn,args,target),{
          set(array,k,value,receiver) {
            const ok = Reflect.set(array,k,value,receiver);
            assert.equal(ok,true,path);
            edits.push([k,value,array.length,Object.hasOwn(array,"1")]);
            return ok;
          },
          get(array,k,receiver) {
            if (active) reads.push(k);
            return Reflect.get(array,k,receiver);
          },
        });
        return current;
      },
    })});
    track(method,"atan2",(fn,self,args)=>{
      const n = samples[calls];
      assert.equal(self,method,path);
      assert.equal(ctx.i,calls,path);
      assert.equal(calls,checks,path);
      assert.deepEqual([...args],varyingY?[n,fixed]:[fixed,n],path);
      assert.equal(reads.at(-1),String(calls),path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,zero,path);
      calls++;
      return result;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(calls,checks+1,path);
      const n = samples[checks];
      const text = !negative ? n : varyingY?"("+n+", Infinity)":"(-0, "+n+")";
      assert.deepEqual([...args],[zero,zero,text],path);
      checks++;
      return Reflect.apply(fn,self,args);
    });
  }
  return result => {
    active = false;
    assert.equal(result,undefined,path);
    const array = varyingY?ctx.y:ctx.x;
    assert.equal(Object.getPrototypeOf(array),proto,path);
    assert.equal(varyingY?ctx.x:ctx.y,fixed,path);
    assert.equal(varyingY?ctx.ynum:ctx.xnum,3,path);
    assert.equal(ctx.i,3,path);
    assert.equal(array.length,3,path);
    assert.deepEqual(Object.keys(array),["0","1","2"],path);
    assert.deepEqual([...array],samples,path);
    if (!instrument) return;
    assert.equal(array,current,path);
    assert.equal(calls,probes,path);
    assert.equal(checks,probes,path);
    const [a,b,c] = samples;
    assert.deepEqual(edits,varyingY ?
      [["0",a,1,false],["1",b,2,true],["2",c,3,true]] :
      [["0",a,1,false],["2",c,3,false],["1",b,3,true]],path);
    assert.deepEqual(reads,["0","0","1","1","2","2"],path);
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

export const mathAngle = makeObserver(cases,monitor);
