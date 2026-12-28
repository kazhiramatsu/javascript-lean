import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);


const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
const paths = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/(buffer-arg|length-arg|typedarray-arg)\/([^/]+)\.js$/;

// Each plan describes expected raw arguments and observations without
// replacing the constructor or harness result with a table entry.
const buffer = Symbol("source buffer"), symbol = Symbol("symbol argument");
const conversion = Symbol("convert argument");
const range = (...args) => ({args,error:"RangeError"});
const type = (...args) => ({args,error:"TypeError"});
const throwing = (...args) => ({args,error:"Test262Error"});
const returns = (offset,length,...args) => ({args,offset,length});
const cases = {
  "buffer-arg": {
    "bufferbyteoffset-throws-from-modulo-element-size": w => ({
      bytes:1,outside:true,calls:[range(buffer),range(buffer,0,undefined)]}),
    "byteoffset-is-negative-throws": w => ({
      bytes:8,outside:true,calls:[range(buffer,-1),range(buffer,-Infinity)]}),
    "byteoffset-is-negative-zero": w => ({bytes:8,calls:[returns(0,8/w,buffer,-0)]}),
    "byteoffset-is-symbol-throws": w => ({bytes:8,outside:true,calls:[type(buffer,symbol)]}),
    "byteoffset-throws-from-modulo-element-size": w => ({bytes:8,outside:true,calls:[range(buffer,7)]}),
    "byteoffset-to-number-detachbuffer": w => ({
      bytes:3*w,calls:[type(buffer,conversion)],coercion:w,detach:true}),
    "byteoffset-to-number-throws": w => ({
      bytes:8,outside:true,calls:[throwing(buffer,conversion)],coercion:"throw"}),
    "defined-length-and-offset": w => ({
      bytes:3*w,shape:true,calls:[returns(w,2,buffer,w,2),returns(w,0,buffer,w,0)]}),
    "defined-length": w => ({
      bytes:16*w,shape:true,calls:[returns(0,4,buffer,0,4),returns(0,0,buffer,0,0)]}),
    "defined-negative-length": w => ({
      bytes:16,outside:true,calls:[range(buffer,0,-1),range(buffer,0,-Infinity)]}),
    "defined-offset": w => ({
      bytes:4*w,shape:true,calls:[returns(2*w,2,buffer,2*w),returns(0,4,buffer,0)]}),
    "detachedbuffer": w => ({bytes:3*w,calls:[type(buffer)],detach:true,before:true}),
    "excessive-length-throws": w => ({bytes:w,calls:[range(buffer,0,w*2)]}),
    "excessive-offset-throws": w => ({bytes:w,calls:[range(buffer,w*2),range(buffer,w*2,undefined)]}),
    "excessive-offset-throws-resizable-ab": w => ({
      bytes:w,resizable:true,calls:[range(buffer,w*2),range(buffer,w*2,undefined)]}),
    "is-referenced": w => ({bytes:w,calls:[returns(0,1,buffer),returns(0,1,buffer)]}),
    "length-access-throws": w => ({
      bytes:8,outside:true,calls:[throwing(buffer,0,conversion)],coercion:"throw"}),
    "length-is-symbol-throws": w => ({bytes:8,outside:true,calls:[type(buffer,0,symbol)]}),
    "length-to-number-detachbuffer": w => ({
      bytes:3*w,calls:[type(buffer,0,conversion)],coercion:1,detach:true}),
  },
  "length-arg": {
    "is-infinity-throws-rangeerror": w => ({calls:[range(Infinity)]}),
    "is-negative-integer-throws-rangeerror": w => ({calls:[range(-1),range(-Infinity)]}),
    "is-symbol-throws": w => ({calls:[type(symbol)]}),
  },
  "typedarray-arg": {
    "throw-type-error-before-custom-proto-access": w => ({getter:true,calls:[type(symbol)]}),
  },
};

function plan(path) {
  const [,group,input,stem] = paths.exec(path) ?? [];
  if (!stem) return;
  const big = !!group, shared = stem.endsWith("-sab"), name = stem.replace(/-sab$/,"");
  if (!Object.hasOwn(cases[input],name)) return;
  const select = cases[input][name];
  const {detach,resizable,getter,outside,calls} = select(1);
  if ((shared && (input !== "buffer-arg" || resizable || detach)) || (big && (resizable || getter))) return;
  const profile = detach ? "typedCtorDetach" : "typedCtorBuffer";
  const symbols = calls.some(call => call.args.includes(symbol)) && !getter;
  const wide = !big && name.endsWith("-modulo-element-size");
  return {path,profile,big,shared,select,detach,resizable,getter,symbols,wide,outside,input};
}
export const typedCtorBufferProfile = path => plan(path)?.profile;

export function typedCtorBufferMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {big,shared,detach,getter,resizable,symbols} = info;
  const features = [...(big ? ["BigInt"] : []),...(getter ? ["Reflect"] : []),
    ...(symbols ? ["Symbol"] : []),...(shared ? ["SharedArrayBuffer"] : []),
    "TypedArray",...(resizable ? ["resizable-arraybuffer"] : [])];
  const extra = detach ? ["detachArrayBuffer.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js",...extra],[...helpers.keys(),...extra]],path);
}

function watchBacking(ctx,info,active) {
  const {path,shared,resizable,outside,select} = info;
  const key = shared ? "SharedArrayBuffer" : "ArrayBuffer";
  let outer;
  ctx[key] = new Proxy(ctx[key],{
    construct(fn,args) {
      const state = active();
      assert.equal(!!state,!outside,path);
      const {bytes} = state ?? select(1);
      assert.equal(args.length,resizable ? 2 : 1,path);
      assert.equal(args[0],bytes,path);
      if (resizable) assert.equal(args[1].maxByteLength,bytes,path);
      const value = Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(value),fn.prototype,path);
      assert.equal(value.byteLength,bytes,path);
      if (resizable) {
        assert.equal(value.resizable,true,path);
        assert.equal(value.maxByteLength,bytes,path);
      }
      if (state) {
        assert.equal(state.input,undefined,path);
        state.input = value;
      } else {
        assert.equal(outer,undefined,path);
        outer = value;
      }
      return value;
    }
  });
  return () => outer;
}

function observeDetach(ctx,active,path) {
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      const state = active();
      assert.equal(args.length,1,path);
      assert.equal(args[0],state.input,path);
      assert.equal(state.input.byteLength,state.bytes,path);
      state.log.push("detach");
      const result = Reflect.apply(fn,self,args);
      assert.equal(state.input.detached,true,path);
      assert.equal(state.input.byteLength,0,path);
      return result;
    }
  });
}

function observeCoercion(ctx,state,x) {
  const {path,coercion} = state;
  const d = Object.getOwnPropertyDescriptor(x,"valueOf");
  assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
  assert.equal(typeof d.value,"function",path);
  Object.defineProperty(x,"valueOf",{...d,value:new Proxy(d.value,{
    apply(fn,self,args) {
      assert.equal(self,x,path);
      assert.equal(args.length,0,path);
      state.log.push("valueOf");
      let result;
      try { result = Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(coercion,"throw",path);
        assert.equal(e.constructor,ctx.Test262Error,path);
        state.thrown = e;
        state.log.push("throw");
        throw e;
      }
      assert.equal(result,coercion,path);
      state.log.push("return");
      return result;
    }
  })});
  return () => Object.defineProperty(x,"valueOf",d);
}

function answer(state,spec,view) {
  const {path,C,input} = state;
  assert.equal(Object.getPrototypeOf(view),C.prototype,path);
  assert.equal(view.constructor,C,path);
  assert.equal(view.buffer,input,path);
  assert.equal(view.byteOffset,spec.offset,path);
  assert.equal(view.length,spec.length,path);
  assert.equal(view.byteLength,spec.length*C.BYTES_PER_ELEMENT,path);
  assert.ok(!state.seen.has(view),path);
  state.seen.add(view);
  state.log.push("view");
}

function invoke(ctx,state,args,run) {
  const {path,calls,input,getter} = state;
  const spec = calls[state.count++];
  assert.equal(args.length,spec.args.length,path);
  let restore;
  for (let i=0; i<args.length; ++i) {
    const wanted = spec.args[i], value = args[i];
    if (wanted === conversion) restore = observeCoercion(ctx,state,value);
    else if (wanted === symbol) {
      assert.equal(typeof value,"symbol",path);
      assert.equal(value.description,getter ? undefined : "1",path);
    } else assert.equal(value,wanted === buffer ? input : wanted,path);
  }
  state.log.push("construct");
  let result;
  try { result = run(); }
  catch (e) {
    assert.ok(spec.error,path);
    assert.equal(e.constructor,ctx[spec.error],path);
    if (state.thrown) assert.equal(e,state.thrown,path);
    state.log.push(spec.error);
    throw e;
  } finally { restore?.(); }
  assert.equal(spec.error,undefined,path);
  answer(state,spec,result);
  return result;
}

function observeGetter(ctx,active,path) {
  let target,methods = 0,reads = 0;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [obj,key,d] = args;
      assert.equal(methods++,0,path);
      assert.equal(key,"prototype",path);
      assert.equal(typeof d.get,"function",path);
      target = obj;
      const proxy = new Proxy(d.get,{
        apply(get,holder,xs) {
          reads++;
          return Reflect.apply(get,holder,xs);
        }
      });
      return Reflect.apply(fn,self,[obj,key,{...d,get:proxy}]);
    }
  });
  ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
    apply(fn,self,args) {
      const state = active();
      assert.equal(args.length,3,path);
      assert.equal(args[0],state.C,path);
      assert.equal(args[2],target,path);
      return invoke(ctx,state,args[1],() => Reflect.apply(fn,self,args));
    }
  });
  return () => assert.deepEqual([methods,reads],[1,0],path);
}

function expected(state) {
  const trace = state.before ? ["detach"] : [];
  for (const call of state.calls) {
    if (!state.shape) trace.push("construct");
    if (state.coercion === "throw") trace.push("valueOf","throw");
    else if (state.coercion !== undefined) trace.push("valueOf","detach","return");
    trace.push(call.error ?? "view");
  }
  return trace;
}

export function typedCtorBufferPlan(row,source,harness,profile) {
  typedCtorBufferMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  const {big,wide,getter,detach,select} = info;
  if (detach) assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
  return ctx => {
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const roster = factoryRoster(ctx,big,!wide).filter(x => !wide || x.ctor.BYTES_PER_ELEMENT > 1);
    const seen = new Set();
    let callbacks = 0, visits = 0, current;
    const active = () => current;
    const input = info.input === "buffer-arg" ? watchBacking(ctx,info,active) : () => undefined;
    if (detach) observeDetach(ctx,active,path);
    const finish = getter && observeGetter(ctx,active,path);
    // Preserve constructor identity for sameValue(ta.constructor, TA).
    // The source also requests Object.getPrototypeOf on each fresh view.
    if (select(1).shape) {
      ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
        apply(fn,self,args) {
          assert.equal(args.length,1,path);
          answer(current,current.calls[current.count++],args[0]);
          return Reflect.apply(fn,self,args);
        }
      });
    }
    ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(callbacks++,0,path);
        assert.equal(args.length,wide ? 2 : 3,path);
        if (wide) assert.deepEqual(Array.from(args[1]),Array.from(new Set(roster.map(x => x.ctor))),path);
        else {
          assert.equal(args[1],null,path);
          assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        }
        const callback = new Proxy(args[0],{
          apply(body,receiver,pair) {
            const [C,make] = pair;
            const item = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(C,item.ctor,path);
            assert.equal(make.name,item.name,path);
            const state = current = {path,C,seen,input:input(),...select(C.BYTES_PER_ELEMENT),count:0,log:[]};
            const ctor = (state.shape || getter) ? C : new Proxy(C,{
              construct(fn,xs) {
                return invoke(ctx,state,xs,() => Reflect.construct(fn,xs,fn));
              }
            });
            const result = Reflect.apply(body,receiver,[ctor,make]);
            assert.equal(state.count,state.calls.length,path);
            assert.deepEqual(state.log,expected(state),path);
            if (state.bytes !== undefined)
              assert.equal(state.input.byteLength,detach ? 0 : state.bytes,path);
            current = undefined;
            return result;
          }
        });
        return Reflect.apply(fn,self,[callback,...args.slice(1)]);
      }
    });
    return completion => {
      if (finish) finish();
      assert.equal(completion,undefined,path);
      assert.deepEqual([callbacks,visits],[1,roster.length],path);
      return detach ? visits : undefined;
    };
  };
}
