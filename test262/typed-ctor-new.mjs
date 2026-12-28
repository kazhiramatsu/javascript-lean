import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/(buffer-arg|length-arg|no-args|object-arg|typedarray-arg)\/([^/]+)\.js$/;
const ext = "new-instance-extensibility";
const copy = "typedarray-arg", bytes = "buffer-arg", count = "length-arg", obj = "object-arg";
const values = "as-array-returns", zeros = "init-zeros", shape = "returns-object", pair = "returns-new-instance";
const reject = "undefined-newtarget-throws", bare = "invoked-with-undefined-newtarget";

function description(path) {
  const [,group,input,label] = paths.exec(path) ?? [];
  if (!label) return;
  const big = !!group, shared = label.endsWith("-sab");
  const kind = label.replace(/-sab$/,"");
  if (shared && input !== bytes) return;
  if (kind !== ext && !(input === bytes && (kind === pair || kind === bare)) &&
      !(input !== bytes && kind === reject) && !(input === obj && kind === values) &&
      !((input === "no-args" || input === count) && kind === shape) &&
      !(input === count && kind === zeros)) return;
  const via = input === count || (kind === reject && (input === copy || input === obj)) ||
    (kind === values && big);
  return {path,input,kind,via,big,shared};
}

export const typedCtorNewProfile = path => description(path) ? "typedCtorNew" : undefined;
export function typedCtorNewMetadata(row,profile = "typedCtorNew") {
  const path = row.path;
  assert.equal(profile,"typedCtorNew",path);
  assert.equal(typedCtorNewProfile(path),profile,path);
  const {big,shared} = description(path);
  const features = [...(big ? ["BigInt"] : []),...(shared ? ["SharedArrayBuffer"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],[...helpers.keys()]],path);
}

function watchFactory(state,fn) {
  const {path,input,kind} = state;
  return new Proxy(fn,{
    apply(make,self,args) {
      assert.equal(state.made++,0,path);
      assert.equal(args.length,1,path);
      if (input === obj) assert.deepEqual(Array.from(args[0]),kind === reject ? [] : [7n,42n],path);
      else assert.equal(args[0],kind === zeros ? 9 : kind === reject && input === count ? 0 : 4,path);
      state.arg = Reflect.apply(make,self,args);
      return state.arg;
    }
  });
}

function assertView(ctx,state,result,receivers) {
  const {C,input,kind,path,big,shared} = state;
  const position = state.seen++;
  const cast = big ? BigInt : Number;
  const expected = kind === values ? [7,42].map(cast) : input === obj ? [0,1,2].map(cast) : null;
  const n = expected?.length ?? (kind === pair ? (position ? 0 : 4) :
    input === bytes ? 8/C.BYTES_PER_ELEMENT : kind === zeros ? 9 :
    input === count || (kind === reject && input === copy) ? 4 : 0);
  assert.equal(Object.getPrototypeOf(result),C.prototype,path);
  assert.equal(result.constructor,C,path);
  assert.ok(!receivers.has(result) && Object.isExtensible(result),path);
  receivers.add(result);
  assert.equal(result.length,n,path);
  assert.equal(result.byteOffset,0,path);
  assert.equal(result.byteLength,n*C.BYTES_PER_ELEMENT,path);
  for (let i=0; i<n; ++i) assert.equal(result[i],expected ? expected[i] : cast(0),path);
  if (input === bytes) {
    assert.equal(result.buffer,state.buffers[position],path);
    assert.equal(Object.getPrototypeOf(result.buffer),(shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer).prototype,path);
  }
  if (state.via && state.arg instanceof ctx.ArrayBuffer) assert.equal(result.buffer,state.arg,path);
  if (input === copy && kind === ext) {
    const donor = position ? ctx.typedArraySample2 : ctx.typedArraySample1;
    assert.equal(Object.isExtensible(donor),position === 0,path);
    assert.notEqual(result,donor,path);
    assert.notEqual(result.buffer,donor.buffer,path);
  }
}

function onCall(ctx,state,args) {
  const {path,input,big} = state;
  const i = state.calls++;
  assert.equal(args.length,input === "no-args" ? 0 : 1,path);
  if (input === count) assert.equal(args[0],i ? Infinity : state.arg,path);
  if (input === copy) assert.equal(args[0],state.arrays[0],path);
  if (input === bytes) {
    assert.equal(args[0],state.buffers[0],path);
    assert.equal(args[0].byteLength,big ? state.C.BYTES_PER_ELEMENT : 4,path);
  }
  if (input === obj) {
    if (i) assert.equal(args[0],state.arg,path);
    else {
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),[],path);
    }
  }
}

// When the test compares TA identity, leave the constructor untouched
// and observe results at the original Object.getPrototypeOf call.
function watchCtor(ctx,state,receivers) {
  const {path,input,kind,C} = state;
  if (state.shape) return C;
  return new Proxy(C,{
    apply(fn,self,args) {
      assert.ok(kind === bare || kind === reject,path);
      onCall(ctx,state,args);
      try {
        return Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(error.constructor,ctx.TypeError,path);
        state.errors++;
        throw error;
      }
    },
    construct(fn,args) {
      assert.equal(args.length,input === "no-args" ? 0 : 1,path);
      if (state.via) assert.equal(args[0],state.arg,path);
      if (input === bytes) assert.equal(args[0],state.buffers[0],path);
      if (input === copy && kind === ext)
        assert.equal(args[0],state.arrays.length ? ctx.typedArraySample2 : ctx.typedArraySample1,path);
      const value = Reflect.construct(fn,args,fn);
      state.arrays.push(value);
      assertView(ctx,state,value,receivers);
      return value;
    }
  });
}

function install(ctx,info,current,receivers) {
  const {path,input,shared,kind} = info;
  let closed = 0;
  if (input === bytes) {
    const label = shared ? "SharedArrayBuffer" : "ArrayBuffer";
    ctx[label] = new Proxy(ctx[label],{
      construct(fn,args) {
        const run = current();
        const b = Reflect.construct(fn,args,fn);
        assert.equal(args.length,1,path);
        assert.equal(args[0],b.byteLength,path);
        assert.equal(b[shared ? "growable" : "resizable"],false,path);
        run.buffers.push(b);
        return b;
      }
    });
  }
  if (input === copy && kind === ext) {
    ctx.Object.preventExtensions = new Proxy(ctx.Object.preventExtensions,{
      apply(fn,self,args) {
        assert.equal(closed++,0,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],ctx.typedArraySample2,path);
        assert.ok(Object.isExtensible(args[0]),path);
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,args[0],path);
        assert.equal(Object.isExtensible(out),false,path);
        return out;
      }
    });
  }
  if (kind === ext) {
    ctx.Object.isExtensible = new Proxy(ctx.Object.isExtensible,{
      apply(fn,self,args) {
        const run = current();
        assert.equal(args.length,1,path);
        assert.equal(args[0],run.arrays[run.checked++],path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        return result;
      }
    });
  }
  if (info.shape) {
    ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
      apply(fn,self,args) {
        const run = current();
        const result = Reflect.apply(fn,self,args);
        if (run) {
          assert.equal(args.length,1,path);
          assertView(ctx,run,args[0],receivers);
          assert.equal(result,run.C.prototype,path);
        }
        return result;
      }
    });
  }
  return () => assert.equal(closed,kind === ext && input === copy ? 1 : 0,path);
}

export function typedCtorNewPlan(row,source,harness,profile = "typedCtorNew") {
  typedCtorNewMetadata(row,profile);
  const path = row.path;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = description(path);
  const {input,kind,big,via} = info;
  info.shape = kind === shape || kind === pair || kind === values;
  return ctx => {
    const roster = factoryRoster(ctx,big,!via);
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    let helpers = 0, visits = 0, active;
    const receivers = new Set();
    const finish = install(ctx,info,() => active,receivers);
    ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(helpers++,0,path);
        assert.equal(args.length,via ? 1 : 3,path);
        if (!via) {
          assert.equal(args[1],null,path);
          assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        }
        const visit = new Proxy(args[0],{
          apply(body,that,pairArgs) {
            const [C,make] = pairArgs;
            const entry = roster[visits++];
            assert.equal(pairArgs.length,2,path);
            assert.equal(C,entry.ctor,path);
            assert.equal(make.name,entry.name,path);
            active = {...info,C,seen:0,checked:0,made:0,calls:0,errors:0,buffers:[],arrays:[]};
            const TA = watchCtor(ctx,active,receivers);
            const answer = Reflect.apply(body,that,[TA,watchFactory(active,make)]);
            const rejected = kind === bare || kind === reject;
            const failures = rejected ? (input === count || input === obj ? 2 : 1) : 0;
            const outputs = rejected ? (input === copy ? 1 : 0) :
              kind === pair || (kind === ext && input === copy) ? 2 : 1;
            assert.deepEqual([active.calls,active.errors,active.seen,active.checked,active.made,active.buffers.length],
              [failures,failures,outputs,kind === ext ? outputs : 0,via ? 1 : 0,input === bytes ? kind === pair ? 2 : 1 : 0],
              path);
            active = undefined;
            return answer;
          }
        });
        return Reflect.apply(fn,self,[visit,...args.slice(1)]);
      }
    });
    return () => {
      finish();
      assert.deepEqual([helpers,visits],[1,roster.length],path);
    };
  };
}
