import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/objects.js",{"sha256":"3eb56a6b9e16b07c16b317b8d20fc1f5fc51562653029fdb5f658e748e39b340","kind":"methods","probes":33,"profile":"smGeneratorObjects","caught":25,"invoked":20}],
]);

export const smGeneratorObjects=makeObserver(cases,(ctx,{path},mode,spec)=>{
  const proto=new Script("Object.getPrototypeOf((function*(){}).prototype)").runInContext(ctx,{timeout:1000});
  const descriptor=Object.getOwnPropertyDescriptor(proto,Symbol.toStringTag);
  assert.equal(descriptor.value,"Generator",path);
  assert.equal("close" in proto,false,path);
  const steps=["next","next","return","throw",null];
  const receivers=[],errors=new Set();
  let count=0,invoked=0,iter,own,forwarded;
  function start(fn,check){
    ctx.assert[fn]=new Proxy(ctx.assert[fn],{
      apply(target,self,args){
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,2,path);
        const result=check(count++,target,self,args);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  ctx.Object.getPrototypeOf=new Proxy(ctx.Object.getPrototypeOf,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(iter,undefined,path);
      iter=args[0];
      own=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(own),proto,path);
      assert.deepEqual(Reflect.ownKeys(iter),[],path);
      return own;
    }
  });
  start("sameValue",(i,fn,self,args)=>{
    const expected=[own,true,"[object Generator]",,,1,1,1];
    assert.ok(i in expected,path);
    assert.notEqual(own,undefined,path);
    assert.equal(args[0],expected[i],path);
    assert.equal(args[1],expected[i],path);
    return Reflect.apply(fn,self,args);
  });
  start("compareArray",(i,fn,self,args)=>{
    assert.equal(i,3,path);
    assert.notEqual(args[0],args[1],path);
    for(const a of args) {
      assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
      assert.equal(a.length,0,path);
      assert.deepEqual(Reflect.ownKeys(a),["length"],path);
    }
    return Reflect.apply(fn,self,args);
  });
  start("notSameValue",(i,fn,self,args)=>{
    assert.equal(i,4,path);
    assert.equal(args[1],iter,path);
    assert.notEqual(args[0],iter,path);
    assert.equal(Object.getPrototypeOf(args[0]),own,path);
    return Reflect.apply(fn,self,args);
  });
  for(const m of ["next","return","throw"]) {
    assert.equal(proto[m].length,1,path);
    proto[m]=new Proxy(proto[m],{
      apply(fn,self,args) {
        const index=count-9;
        const j=index%5, group=Math.floor(index/5);
        assert.equal(m,steps[j],path);
        assert.deepEqual([...args],j===0?[]:[1],path);
        if (j===0) {
          assert.equal(receivers.length,group,path);
          receivers.push(self);
        }
        assert.equal(self,receivers[group],path);
        invoked++;
        try {
          Reflect.apply(fn,self,args);
        } catch(e) {
          forwarded=e;
          throw e;
        }
        assert.fail(path);
      }
    });
  }
  start("throws",(i,fn,self,[ctor,thunk])=>{
    assert.ok(i>=8 && i<spec.probes,path);
    assert.equal(ctor,ctx.TypeError,path);
    let caught;
    forwarded=undefined;
    const before=invoked;
    const spy=new Proxy(thunk,{
      apply(target,receiver,args) {
        assert.equal(caught,undefined,path);
        assert.equal(args.length,0,path);
        try { return Reflect.apply(target,receiver,args); }
        catch (e) { caught=e; throw e; }
      }
    });
    const out=Reflect.apply(fn,self,[ctor,spy]);
    const missing=steps[(i-8)%5]===null;
    assert.equal(invoked-before,missing?0:1,path);
    assert.equal(Object.getPrototypeOf(caught),ctx.TypeError.prototype,path);
    assert.equal(forwarded,missing?undefined:caught,path);
    assert.equal(errors.has(caught),false,path);
    errors.add(caught);
    return out;
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(errors.size,spec.caught,path);
    assert.equal(invoked,spec.invoked,path);
    assert.equal(receivers.length,5,path);
    const [number,obj,fn,g,p]=receivers;
    assert.equal(number,1,path);
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(obj),[],path);
    assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
    assert.equal(g.name,"g",path);
    assert.equal(g.prototype,p,path);
    assert.notEqual(p,own,path);
    assert.equal(Object.getPrototypeOf(p),proto,path);
    assert.deepEqual(Reflect.ownKeys(p),[],path);
  };
});
