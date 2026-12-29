import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/slice\/(BigInt\/)?detached-buffer-(get-ctor|speciesctor-get-species-custom-ctor-throws|(zero-count-)?custom-ctor-(same|other)-targettype)\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (!hit) return;
  const big = !!hit[1], getter = hit[2] === "get-ctor";
  return {big,getter,pair:!!hit[3],same:hit[4] === "same",other:hit[4] === "other",
    destination:hit[2].startsWith("speciesctor-")};
}

export function typedSliceDetachProfile(path) {
  if (script(path)) return "typedSliceDetach";
}

export function typedSliceDetachMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === "typedSliceDetach",row.path);
  const features = ["align-detached-buffer-semantics-with-web-reality",...(spec.big ? ["BigInt"] : []),
    ...(spec.big && spec.getter ? [] : ["Symbol.species"]),"TypedArray"];
  const includes = ["testTypedArray.js","detachArrayBuffer.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedSliceDetachPlan(row,source,harness,profile) {
  typedSliceDetachMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,script(row.path));
}

function observe(ctx,path,{big,getter,pair,same,other,destination}) {
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const sizes = pair ? [0,4] : [1], count = pair ? 0 : 1;
  const zero = big ? 0n : 0;
  const seen = new Set();
  let main = 0, cursor = 0, total = 0, run;
  function fresh(x) {
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  function target(C) {
    if (!other) return C;
    const [pivot,alt] = big ? [ctx.BigInt64Array,ctx.BigUint64Array] :
      pair ? [ctx.Int16Array,ctx.Int8Array] : [ctx.Int8Array,ctx.Int16Array];
    return C === pivot ? alt : pivot;
  }

  // The original getter is installed non-configurably. Interpose at
  // installation, preserving receiver, arguments and its undefined result.
  if (getter) ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      if (!run || args[1] !== "constructor") return Reflect.apply(fn,self,args);
      assert.equal(args.length,3,path);
      const [view,,desc] = args;
      assert.equal(run.installed,undefined,path);
      run.installed = view;
      desc.get = new Proxy(desc.get,{
        apply(body,receiver,input) {
          assert.equal(receiver,view,path);
          assert.equal(run.state.view,view,path);
          assert.equal(input.length,0,path);
          run.state.events.push("getter");
          const out = Reflect.apply(body,receiver,input);
          assert.equal(out,undefined,path);
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });

  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      const state = run.state;
      assert.equal(args.length,1,path);
      const buffer = args[0];
      assert.equal(state.detached,undefined,path);
      assert.equal(buffer === state.buffer,!destination,path);
      assert.equal(buffer.detached,false,path);
      assert.equal(buffer.byteLength,state.n*run.C.BYTES_PER_ELEMENT,path);
      state.events.push("detach");
      const out = Reflect.apply(fn,self,args);
      assert.equal(buffer.detached,true,path);
      assert.equal(buffer.byteLength,0,path);
      state.detached = buffer;
      total++;
      return out;
    }
  });

  // Keep the real TA identity. Both the conditional selection of Other and
  // the assertion on result.constructor depend on strict reference equality.
  function relay(state) {
    const holder = state.view.constructor, key = ctx.Symbol.species;
    if (run.holder) assert.equal(holder,run.holder,path);
    run.holder = holder;
    const original = Object.getOwnPropertyDescriptor(holder,key);
    assert.ok(original?.configurable && original.writable && original.enumerable,path);
    const proxy = new Proxy(original.value,{
      construct(fn,args,newTarget) {
        assert.equal(newTarget,proxy,path);
        assert.deepEqual(Array.from(args),[count],path);
        state.events.push("construct");
        const v = Reflect.construct(fn,args,newTarget);
        state.events.push("returned");
        fresh(v);
        fresh(v.buffer);
        assert.equal(Object.getPrototypeOf(v),target(run.C).prototype,path);
        assert.equal(v.buffer.detached,destination,path);
        if (destination) assert.equal(v.buffer,state.detached,path);
        else assert.deepEqual(Array.from(v),Array(count).fill(zero),path);
        state.product = v;
        return v;
      }
    });
    Object.defineProperty(holder,key,{configurable:true,enumerable:true,get() {
      assert.equal(this,holder,path);
      state.events.push("species");
      return proxy;
    }});
    return () => Object.defineProperty(holder,key,original);
  }

  const proto = ctx.TypedArray.prototype;
  proto.slice = new Proxy(proto.slice,{
    apply(fn,view,args) {
      const n = sizes[run.index];
      assert.ok(run.created && !run.state && n !== undefined,path);
      assert.deepEqual(Array.from(args),run.index ? [1,1] : [],path);
      fresh(view);
      fresh(view.buffer);
      assert.equal(Object.getPrototypeOf(view),run.C.prototype,path);
      assert.equal(view.buffer.detached,false,path);
      assert.deepEqual(Array.from(view),Array(n).fill(zero),path);
      const state = run.state = {n,view,buffer:view.buffer,events:[]};
      if (getter) assert.equal(view,run.installed,path);
      const reset = getter ? undefined : relay(state);
      let out, failure;
      try { out = Reflect.apply(fn,view,args); }
      catch (err) { failure = err; }
      finally { reset?.(); }
      assert.deepEqual(state.events,getter ? ["getter","detach"] :
        ["species","construct","detach",...(same ? ["make"] : []),"returned"],path);
      assert.equal(view.buffer,state.buffer,path);
      assert.equal(view.buffer.detached,!destination,path);
      assert.equal(view.length,destination ? n : 0,path);
      run.index++;
      run.state = undefined;
      run.created = false;
      if (!pair) {
        assert.ok(failure && Object.getPrototypeOf(failure) === ctx.TypeError.prototype,path);
        throw failure;
      }
      assert.equal(failure,undefined,path);
      assert.equal(out,state.product,path);
      assert.equal(out.length,0,path);
      assert.notEqual(out.buffer,view.buffer,path);
      return out;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++main,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,inputs) {
          const row = roster[cursor++];
          assert.equal(inputs.length,2,path);
          assert.equal(inputs[0],row.ctor,path);
          assert.equal(inputs[1].name,row.name,path);
          run = {C:row.ctor,index:0,created:false};
          const factory = new Proxy(inputs[1],{
            apply(make,receiver,values) {
              assert.equal(values.length,1,path);
              if (run.state) {
                assert.ok(same,path);
                assert.equal(values[0],count,path);
                run.state.events.push("make");
              } else {
                assert.equal(run.created,false,path);
                assert.equal(values[0],sizes[run.index],path);
                run.created = true;
              }
              return Reflect.apply(make,receiver,values);
            }
          });
          const answer = Reflect.apply(body,that,[row.ctor,factory]);
          assert.equal(run.index,sizes.length,path);
          assert.equal(run.created,false,path);
          run = undefined;
          return answer;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([main,cursor,total],[1,roster.length,sizes.length*roster.length],path);
    return total;
  };
}
