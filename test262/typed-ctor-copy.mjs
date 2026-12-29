import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/typedarray-arg\/([^/]+)\.js$/;
const helper = big => big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
const copy = "typedCtorCopy";

function describe(path) {
  const [,dir,name] = paths.exec(path) ?? [];
  if (!name) return;
  const big = !!dir;
  const kind = {big,path};
  const tag = /^(same|other)-ctor-buffer-ctor-species-(null|undefined)$/.exec(name);
  if (tag && (tag[1] === "same" || big)) {
    const direct = tag[1] === "other";
    return {...kind,direct,size:direct ? 0 : 4,species:true,nil:tag[2] === "null"};
  }
  if (name === "other-ctor-returns-new-typedarray") return {...kind,direct:true,size:7,paired:true};
  if (name === "same-ctor-returns-new-cloned-typedarray") return {...kind,size:7,same:true};
  if (!big && name === "returns-new-instance") return {...kind,direct:true,size:10,fixed:true};
  if (name === (big ? "src-typedarray-not-big-throws" : "src-typedarray-big-throws"))
    return {...kind,size:16,mixed:true};
}

export function typedCtorCopyProfile(path) {
  if (describe(path)) return copy;
}

export function typedCtorCopyMetadata(row,profile) {
  const {path} = row;
  assert.equal(profile,copy,path);
  const info = describe(path);
  assert.ok(info,path);
  const features = [...(info.big || info.mixed ? ["BigInt"] : []),
    ...(info.species ? ["Symbol.species"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.includes,row.features,row.harness],
    ["positive",null,["sloppy","strict"],[],["testTypedArray.js"],features,[...helpers.keys()]],path);
}

function wrapHelper(ctx,name,roster,direct,path,visit,after) {
  let entries = 0;
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      entries++;
      assert.equal(args.length,direct ? 3 : 1,path);
      if (direct) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      }
      let i = 0;
      const callback = new Proxy(args[0],{
        apply(cb,receiver,pair) {
          const item = roster[i++];
          assert.ok(item,path);
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],item.ctor,path);
          assert.equal(pair[1].name,item.name,path);
          return visit(cb,receiver,pair);
        }
      });
      const value = Reflect.apply(fn,self,[callback,...args.slice(1)]);
      assert.equal(i,roster.length,path);
      after?.();
      return value;
    }
  });
  return () => entries;
}

function inspect(v,C,count,path,resizable=false) {
  assert.ok(ArrayBuffer.isView(v),path);
  assert.equal(Object.getPrototypeOf(v),C.prototype,path);
  assert.equal(v.constructor,C,path);
  assert.equal(v.length,count,path);
  assert.equal(v.byteOffset,0,path);
  assert.equal(v.buffer.resizable,resizable,path);
  assert.equal(v.buffer.byteLength,count*C.BYTES_PER_ELEMENT,path);
  const zero = C.name.startsWith("Big") ? 0n : 0;
  assert.deepEqual(Array.from(v),Array(count).fill(zero),path);
  assert.ok(new Uint8Array(v.buffer).every(x => x === 0),path);
}

function factoryArg(state,factory,count,path) {
  return new Proxy(factory,{
    apply(fn,self,args) {
      assert.equal(state.factoryCalls++,0,path);
      assert.deepEqual(Array.from(args),[count],path);
      state.insideFactory = true;
      try { return Reflect.apply(fn,self,args); }
      finally { state.insideFactory = false; }
    }
  });
}

const resizable = f => /^bound make(?:Resizable|Grown|Shrunk)ArrayBuffer$/.test(f.name);

// A donor's ordinary constructor data property is set before the copy.
// Use forwarding accessors solely in this secondary observation realm.
// A constructor lookup is observable even if it would return a holder
// whose @@species is null or undefined and the output would look right.
function watchBuffer(ctx,path,current) {
  const proto = ctx.TypedArray.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,"buffer");
  Object.defineProperty(proto,"buffer",{...desc,get() {
    const buffer = Reflect.apply(desc.get,this,[]);
    const state = current();
    if (!state || state.insideFactory) return buffer;
    state.readers.push(this);
    if (state.readers.length === 1) {
      assert.ok(!Object.hasOwn(buffer,"constructor"),path);
      Object.defineProperty(buffer,"constructor",{configurable:true,set(value) {
        assert.equal(this,buffer,path);
        delete buffer.constructor;
        assert.ok(Reflect.set(Object.getPrototypeOf(buffer),"constructor",value,buffer),path);
        const own = Object.getOwnPropertyDescriptor(buffer,"constructor");
        assert.ok(own.writable && own.enumerable && own.configurable,path);
        assert.equal(own.value,value,path);
        state.holder = value;
        Object.defineProperty(buffer,"constructor",{configurable:true,enumerable:true,get() {
          state.constructorReads++;
          return value;
        }});
      }});
    }
    return buffer;
  }});
}

function watchSuccess(ctx,info) {
  const {big,path,direct,size,species,paired,same,fixed,nil} = info;
  const roster = factoryRoster(ctx,big,!!direct);
  const results = new WeakSet(), allocations = new WeakSet();
  let active;
  if (species) watchBuffer(ctx,path,() => active);
  for (const name of ["sameValue","notSameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,self,args) {
        if (active && !active.insideFactory)
          active.events.push([name,args[0],args[1]]);
        return Reflect.apply(fn,self,args);
      }
    });
  }
  const total = wrapHelper(ctx,helper(big),roster,direct,path,(fn,self,[C,factory]) => {
    const s = active = {events:[],readers:[],constructorReads:0,factoryCalls:0};
    const done = Reflect.apply(fn,self,[C,factoryArg(s,factory,size,path)]);
    active = undefined;
    assert.equal(s.factoryCalls,direct ? 0 : 1,path);
    const check = (op,x,y) => {
      const [method,left,right] = s.events.shift();
      assert.equal(method,op,path);
      assert.equal(left,x,path);
      assert.equal(right,y,path);
    };
    let src,dst;
    if (species) {
      assert.equal(s.readers.length,2,path);
      [src,dst] = s.readers;
      assert.equal(Object.getPrototypeOf(s.holder),ctx.Object.prototype,path);
      assert.ok(Object.hasOwn(s.holder,ctx.Symbol.species),path);
      assert.equal(s.holder[ctx.Symbol.species],nil ? null : undefined,path);
      assert.equal(Object.getPrototypeOf(dst.buffer),ctx.ArrayBuffer.prototype,path);
      check("sameValue",ctx.ArrayBuffer.prototype,ctx.ArrayBuffer.prototype);
    } else {
      if (!fixed) check("sameValue",size,size);
      [,dst,src] = s.events[0];
      check("notSameValue",dst,src);
      if (fixed) {
        assert.equal(src,ctx.typedArraySample,path);
        check("sameValue",size,size);
      }
      if (paired) assert.equal(src,C === (big ? ctx.BigInt64Array : ctx.Int8Array)
        ? ctx.sample2 : ctx.sample1,path);
      if (same) check("notSameValue",dst.buffer,src.buffer);
      check("sameValue",C,C);
      check("sameValue",C.prototype,C.prototype);
    }
    assert.equal(s.events.length,0,path);
    const a = big ? ctx.BigInt64Array : ctx.Int8Array;
    const b = big ? ctx.BigUint64Array : ctx.Int16Array;
    const donor = !direct ? C : fixed ? a : C === a ? b : a;
    inspect(src,donor,size,path,resizable(factory));
    inspect(dst,C,size,path);
    assert.notEqual(src,dst,path);
    assert.notEqual(src.buffer,dst.buffer,path);
    assert.ok(!results.has(dst) && !allocations.has(dst.buffer),path);
    results.add(dst);
    allocations.add(dst.buffer);
    assert.equal(s.constructorReads,0,path);
    return done;
  });
  return value => {
    assert.equal(value,undefined,path);
    assert.equal(total(),1,path);
  };
}

function watchMismatch(ctx,info) {
  const {big,size,path} = info;
  const donors = factoryRoster(ctx,!big), targets = factoryRoster(ctx,big);
  const slot = big ? "notBigTypedArray" : "bigTypedArray";
  let active;
  const inner = wrapHelper(ctx,helper(big),targets,false,path,(fn,self,[C,unused]) => {
    const {src} = active;
    assert.equal(src,ctx[slot],path);
    let calls = 0, failures = 0;
    const probe = new Proxy(C,{
      construct(target,args,receiver) {
        assert.equal(receiver,probe,path);
        assert.equal(calls++,0,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],src,path);
        try { return Reflect.construct(target,args,target); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          failures++;
          throw error;
        }
      }
    });
    const result = Reflect.apply(fn,self,[probe,new Proxy(unused,{apply(){assert.fail(path);}})]);
    assert.equal(calls,1,path);
    assert.equal(failures,1,path);
    assert.equal(ctx[slot],src,path);
    assert.deepEqual(Array.from(new Uint8Array(src.buffer)),active.bytes,path);
    return result;
  });
  const enter = ctx[helper(big)];
  ctx[helper(big)] = new Proxy(enter,{
    apply(fn,self,args) {
      assert.equal(active.nested++,0,path);
      const src = active.src = ctx[slot];
      inspect(src,active.C,size,path,resizable(active.factory));
      active.bytes = Array.from(new Uint8Array(src.buffer));
      return Reflect.apply(fn,self,args);
    }
  });
  const outer = wrapHelper(ctx,helper(!big),donors,false,path,(fn,self,[C,factory]) => {
    active = {C,factory,factoryCalls:0,nested:0};
    const result = Reflect.apply(fn,self,[C,factoryArg(active,factory,size,path)]);
    assert.equal(active.factoryCalls,1,path);
    assert.equal(active.nested,1,path);
    active = undefined;
    return result;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(outer(),1,path);
    assert.equal(inner(),donors.length,path);
  };
}

export function typedCtorCopyPlan(row,source,harness,profile) {
  typedCtorCopyMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = describe(row.path);
  return ctx => info.mixed ? watchMismatch(ctx,info) : watchSuccess(ctx,info);
}
