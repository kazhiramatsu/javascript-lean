import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/return-finally.js",{"sha256":"1ff662a76b47ca483a36664317e6e8b6dea8da1ec39212b2e2fe5ab86e358c72","kind":"finally","probes":42,"profile":"smFinally","requests":21,"generators":16}],
]);

const end = x => ["next",[],x,true];
const pause = x => ["next",[],x,false];
const caught = (method,args,n) => [method,args,n,"throw"];
const groups = [
  [end(42)], [end(43)], [caught("next",[],43)],
  [end(43)], [end(43)], [end(43)],
  [end(42)], [end(42)], [end(42)], [end(42)], [end(42)],
  [pause(43),end(42)],
  [pause(43),caught("throw",[44],44)],
  [pause(43),["throw",[44],42,true]],
  [pause(43),["return",[44],44,true]],
  [pause(42),["return",[44],44,true]],
];
const calls=groups.flatMap((steps,index)=>steps.map(([method,args,n,done],j)=>({
  method,args,n,done,index,start:j===0,
})));

export const smFinally=makeObserver(cases,(ctx,{path},mode,spec)=>{
  assert.equal(calls.length,spec.requests,path);
  assert.equal(groups.length,spec.generators,path);
  const expected=calls.flatMap(({n,done})=>[[n,n],done==="throw"?[true,true]:[done,done]]);
  assert.equal(expected.length,spec.probes,path);
  const checked=sameChecks(ctx,path,expected);
  const proto=new Script("Object.getPrototypeOf((function*(){}).prototype)").runInContext(ctx,{timeout:1000});
  const iterators=new Set(),functions=new Set(),results=new Set();
  let count=0, checks=0, prior, recent, active, raised;
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(Math.floor(checks/2)+1,count,path);
      assert.equal(ctx.v,recent,path);
      if(raised && checks%2===1) assert.equal(ctx.caught,true,path);
      checks++;
      return Reflect.apply(fn,self,args);
    }
  });
  for (const method of ["next","throw","return"]) {
    proto[method]=new Proxy(proto[method],{
      apply(fn,self,args) {
        assert.equal(checks,count*2,path);
        assert.equal(self,ctx.g,path);
        assert.equal(ctx.v,prior,path);
        const row=calls[count++];
        assert.ok(row,path);
        assert.equal(method,row.method,path);
        assert.deepEqual([...args],row.args,path);
        if (row.start) {
          assert.equal(ctx.f.name,"f",path);
          assert.equal(iterators.has(self),false,path);
          assert.equal(functions.has(ctx.f),false,path);
          iterators.add(self);
          functions.add(ctx.f);
          active=self;
          assert.equal(Object.getPrototypeOf(self),ctx.f.prototype,path);
          assert.equal(Object.getPrototypeOf(ctx.f.prototype),proto,path);
          assert.equal(ctx.caught,row.index<2 ? undefined : row.index===2 || row.index>=12 ? false : true,path);
        } else assert.equal(self,active,path);
        raised=row.done==="throw";
        if(raised) {
          try { Reflect.apply(fn,self,args); }
          catch(error) {
            assert.equal(error,row.n,path);
            recent=prior;
            throw error;
          }
          assert.fail(path);
        }
        const value=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
        assert.equal(results.has(value),false,path);
        results.add(value);
        assert.deepEqual(Reflect.ownKeys(value),["value","done"],path);
        for(const [k,v] of [["value",row.n],["done",row.done]]) {
          const d=Object.getOwnPropertyDescriptor(value,k);
          assert.equal(d.value,v,path);
          assert.ok(d.writable && d.configurable && d.enumerable,path);
        }
        prior=recent=value;
        return value;
      }
    });
  }
  return result=>{
    checked();
    assert.equal(count,spec.requests,path);
    assert.equal(checks,spec.probes,path);
    assert.equal(iterators.size,spec.generators,path);
    assert.equal(functions.size,spec.generators,path);
    assert.equal(results.size,spec.requests-2,path);
    assert.equal(ctx.g,active,path);
    assert.equal(ctx.v,prior,path);
    assert.equal(ctx.caught,false,path);
    assert.equal(result,undefined,path);
  };
});
