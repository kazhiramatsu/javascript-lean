import assert from "node:assert/strict";
import { types } from "node:util";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/includes.js",{"sha256":"91db57f04798ac374ab62cd321030839e61c3026dc6b63f4d4b353d19c4ea915","kind":"includes","probes":590,"profile":"smTypedIncludes","hosts":1}],
]);

// Only the original throwing length accessor is wrapped. Inspect the view
// through the captured intrinsic getter during the observations.
export function trapLength(ctx,path) {
  const changed = new Map();
  let fired = 0;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{apply(fn,self,args) {
    if (args[1] !== "length" || !types.isTypedArray(args[0])) return Reflect.apply(fn,self,args);
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,3,path);
    const [view,,d] = args;
    assert.ok(!changed.has(view),path);
    assert.deepEqual(Reflect.ownKeys(d),["get"],path);
    assert.equal(Object.getPrototypeOf(d),ctx.Object.prototype,path);
    assert.equal(typeof d.get,"function",path);
    d.get = new Proxy(d.get,{apply(g,r,xs) {
      fired++;
      return Reflect.apply(g,r,xs);
    }});
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,view,path);
    const own = Object.getOwnPropertyDescriptor(view,"length");
    assert.equal(own.get,d.get,path);
    assert.equal(own.set,undefined,path);
    assert.equal(own.configurable,false,path);
    assert.equal(own.enumerable,false,path);
    changed.set(view,d.get);
    return out;
  }});
  return {
    check(v) {
      assert.ok(changed.has(v),path);
      assert.equal(Object.getOwnPropertyDescriptor(v,"length").get,changed.get(v),path);
      assert.equal(fired,0,path);
    },
    finish(n) {
      assert.equal(changed.size,n,path);
      assert.equal(fired,0,path);
    }
  };
}

// Track the proxy target separately. The receiver itself must fail the
// internal slot test, even though its live target passed it moments earlier.
export function receiverFailures(ctx,path,tag,index,onCreate,onThrow) {
  const errors = new Set();
  let target, expecting, caught, cursor = 0;
  ctx.Proxy = new Proxy(ctx.Proxy,{construct(fn,args,ctor) {
    assert.equal(args.length,2,path);
    assert.equal(target,undefined,path);
    assert.equal(Reflect.apply(index,args[0],[]),0,path);
    onCreate(args[0]);
    assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(args[1]),[],path);
    target = Reflect.construct(fn,args,ctor);
    assert.ok(types.isProxy(target),path);
    return target;
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],"Assert that "+tag+" fails if this value is not a TypedArray",path);
    const xs = ctx.invalidReceivers;
    assert.equal(xs.length,10,path);
    assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
    if (cursor===0) {
      for (let i=0;i<5;i++) assert.equal(xs[i],[undefined,null,1,false,""][i],path);
      assert.equal(typeof xs[5],"symbol",path);
      assert.equal(Object.getPrototypeOf(xs[6]),ctx.Array.prototype,path);
      assert.equal(xs[6].length,0,path);
      assert.equal(Object.getPrototypeOf(xs[7]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(xs[7]),[],path);
      assert.equal(Object.getPrototypeOf(xs[8]),ctx.RegExp.prototype,path);
      assert.ok(types.isRegExp(xs[8]),path);
      assert.equal(xs[9],target,path);
      assert.ok(types.isProxy(target),path);
    }
    assert.equal(expecting,undefined,path);
    expecting = {value:xs[cursor]};
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assert.ok(caught,path);
    onThrow(cursor,caught);
    expecting = caught = undefined;
    if (++cursor===10) { cursor=0; target=undefined; }
    return result;
  }});
  return {
    active() { return !!expecting; },
    invoke(fn,self,args) {
      assert.equal(expecting.value,self,path);
      assert.equal(caught,undefined,path);
      assert.equal(args.length,0,path);
      try { return Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        caught = e;
        throw e;
      }
    },
    finish(n) {
      assert.equal(errors.size,n,path);
      assert.equal(cursor,0,path);
      assert.equal(target,undefined,path);
      assert.equal(expecting,undefined,path);
    },
  };
}

// Ten local calls, one foreign call and one final poisoned call per constructor.
const calls = [[1],[2],[3],[2,1],[2,-2],[2,-100],["2"],[2,2],[2,-1],[2,100],[2],[2]];
export const smTypedIncludes = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { all, prototype } = shell(ctx,path);
  const index = Object.getOwnPropertyDescriptor(prototype,"length").get;
  const bufferOf = Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const hostile = trapLength(ctx,path);
  const views = new Set(), buffers = new Set();
  let other, prepared, expected;
  let group=0, current=0, denied=0, assertions=0, metadata=false;
  function here() {
    assert.ok(group<20,path);
    assert.equal(ctx.constructor,all[group],path);
    return all[group];
  }
  function inspect(v,size) {
    const ctor=here();
    assert.equal(Object.getPrototypeOf(v),ctor.prototype,path);
    assert.equal(Reflect.apply(index,v,[]),size,path);
    const buffer=Reflect.apply(bufferOf,v,[]);
    assert.equal(Object.getPrototypeOf(buffer),group>=10?ctx.SharedArrayBuffer.prototype:ctx.ArrayBuffer.prototype,path);
    assert.equal(buffer.byteLength,size*ctor.BYTES_PER_ELEMENT,path);
    if (group>=10) assert.equal(buffer,prepared,path);
    else assert.equal(prepared,undefined,path);
    prepared=undefined;
    assert.ok(!views.has(v)&&!buffers.has(buffer),path);
    views.add(v);
    buffers.add(buffer);
    for(let i=0;i<size;i++) assert.equal(v[i],i+1,path);
  }
  const rejects=receiverFailures(ctx,path,"reverse",index,
    v=>{
      assert.equal(current,11,path);
      assert.equal(expected,undefined,path);
      assert.equal(denied,0,path);
      inspect(v,0);
    }, i=>{
      here();
      assert.equal(current,11,path);
      assert.equal(denied++,i,path);
      assertions++;
    });
  function tap(realm) {
    const owner=Object.getPrototypeOf(realm.Int8Array.prototype);
    const method=owner.includes;
    assert.equal(method.name,"includes",path);
    assert.equal(method.length,1,path);
    owner.includes=new Proxy(method,{apply(fn,self,args) {
      here();
      assert.equal(metadata,true,path);
      assert.equal(expected,undefined,path);
      if (rejects.active()) {
        assert.equal(realm,ctx,path);
        return rejects.invoke(fn,self,args);
      }
      assert.ok(current<calls.length,path);
      assert.equal(realm,current===10?other:ctx,path);
      if (current===10) assert.equal(ctx.includes,owner.includes,path);
      if (current===11) {
        assert.equal(denied,10,path);
        hostile.check(self);
      } else {
        assert.equal(denied,0,path);
        assert.equal(Object.hasOwn(self,"length"),false,path);
      }
      const row=calls[current];
      assert.equal(args.length,row.length,path);
      for(let i=0;i<row.length;i++) assert.equal(args[i],row[i],path);
      inspect(self,3);
      const out=Reflect.apply(fn,self,args);
      expected=current<6||current>=10;
      assert.equal(out,expected,path);
      if (current===11) hostile.check(self);
      return out;
    }});
  }
  tap(ctx);
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    here();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    if (!other) {
      other=ctx.otherGlobal;
      assert.notEqual(other.TypeError,ctx.TypeError,path);
      tap(other);
    }
    if (!metadata) {
      assert.equal(args[0],1,path);
      metadata=true;
    } else if (expected===undefined) {
      assert.ok(group>=10,path);
      assert.equal(prepared,undefined,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
      prepared=args[0];
    } else {
      assert.equal(args[0],expected,path);
      expected=undefined;
      if (++current===calls.length) {
        metadata=false;
        current=denied=0;
        group++;
      }
    }
    const result=Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assertions++;
    return result;
  }});
  return output=>{
    assert.equal(output,undefined,path);
    assert.equal(ctx.otherGlobal,other,path);
    assert.equal(group,20,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal(views.size,260,path);
    assert.equal(buffers.size,260,path);
    assert.equal(prepared,undefined,path);
    assert.equal(expected,undefined,path);
    rejects.finish(200);
    hostile.finish(20);
  };
});
