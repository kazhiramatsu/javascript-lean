import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = /^test\/built-ins\/(TypedArray|TypedArrayConstructors)\/(from|of)\/(BigInt\/)?([^/]+)\.js$/;
const iterator = ["@@iterator","open","next","advance"];
const fromCases = new Map([
  ["arylk-get-length-error",["@@iterator","length"]],
  ["arylk-to-length-error",["@@iterator","length","@@toPrimitive","valueOf","convert"]],
  ["iter-access-error",["@@iterator"]],
  ["iter-invoke-error",iterator.slice(0,2)],
  ["iter-next-error",iterator],
  ["iter-next-value-error",[...iterator,"done","value"]],
  ["mapfn-is-not-callable",[]],
]);
const bothCases = new Set(["custom-ctor","custom-ctor-does-not-instantiate-ta-throws",
  "invoked-as-func","this-is-not-constructor"]);

function plan(path) {
  const m = paths.exec(path);
  if (!m) return;
  const [,kind,method,group,stem] = m;
  const inside = kind === "TypedArrayConstructors", big = !!group;
  if (!inside && big) return;
  const from = method === "from";
  if ((!from || !fromCases.has(stem)) && (!inside || !bothCases.has(stem))) return;
  const mapper = stem === "mapfn-is-not-callable";
  const custom = stem.startsWith("custom-ctor");
  const raises = (fromCases.has(stem) && !mapper) || stem === "custom-ctor";
  const events = custom ? [...(from ? [...iterator,"done"] : []),"construct"] : (fromCases.get(stem) ?? []);
  return {path,inside,big,method,from,stem,mapper,custom,raises,events,profile:"typedStaticGate"};
}

export const typedStaticProfile = path => plan(path)?.profile;

export function typedStaticMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {big,stem,mapper} = info;
  const features = [...(big ? ["BigInt"] : []),...(mapper ? ["Symbol"] : []),
    ...(mapper || stem.startsWith("iter-") ? ["Symbol.iterator"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],[...helpers.keys()]],path);
}

function capture(state,fn) {
  try {
    return fn();
  } catch (error) {
    state.error ??= error;
    throw error;
  }
}

const stages = {
  "@@iterator":["open","iterator"],
  next:["advance","result"],
  valueOf:["convert",null],
};

// Keep the original receiver of every accessor and native call. Do not
// request iterator values, length, or coercion methods from the observer.
function watched(state,target,role) {
  const {path,log} = state;
  const proxy = new Proxy(target,{
    get(original,key,self) {
      assert.equal(self,proxy,path);
      const event = key === Symbol.iterator ? "@@iterator" :
        key === Symbol.toPrimitive ? "@@toPrimitive" : key;
      log.push(event);
      const value = capture(state,() => Reflect.get(original,key,original));
      if (role === "source" && key === "length" && value !== null && typeof value === "object")
        return watched(state,value,"offset");
      if (typeof value !== "function") return value;
      const [step,nextRole] = stages[event];
      return new Proxy(value,{
        apply(fn,receiver,args) {
          assert.equal(receiver,proxy,path);
          assert.equal(args.length,0,path);
          log.push(step);
          const v = capture(state,() => Reflect.apply(fn,original,args));
          return nextRole ? watched(state,v,nextRole) : v;
        }
      });
    }
  });
  return proxy;
}

function observeCtor(info,state,target) {
  const {path,from} = info;
  const candidate = new Proxy(target,{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,candidate,path);
      assert.deepEqual(Array.from(args),[from ? 0 : 1],path);
      state.log.push("construct");
      const value = capture(state,() => Reflect.construct(fn,args,fn));
      assert.equal(Object.getPrototypeOf(value),fn.prototype,path);
      assert.equal(ArrayBuffer.isView(value),false,path);
      return value;
    }
  });
  return candidate;
}

function checkMapper(ctx,arg,index,path) {
  switch (index) {
    case 0: assert.equal(arg,null,path); break;
    case 1: assert.equal(arg,42,path); break;
    case 2: assert.equal(arg,"",path); break;
    case 3: assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path); break;
    case 4: assert.ok(Array.isArray(arg) && arg.length === 0,path); break;
    case 5: assert.equal(arg,true,path); break;
    case 6: assert.equal(typeof arg,"symbol",path); break;
    default: assert.fail(path);
  }
}

function observeCall(ctx,info,caller,fn,self,args) {
  const {path,method,from,stem,custom,mapper,big,raises,events} = info;
  const state = {path,log:[]};
  const actual = args.slice();
  if (stem === "invoked-as-func") assert.equal(self,undefined,path);
  else if (stem === "this-is-not-constructor") assert.equal(self,ctx.m,path);
  else if (custom) self = observeCtor(info,state,self);
  else assert.equal(self,caller.ctor,path);
  if (from) {
    assert.equal(args.length,mapper ? 2 : 1,path);
    const src = args[0];
    if (fromCases.has(stem)) assert.equal(src,stem.startsWith("iter-") ? ctx.iter : ctx.arrayLike,path);
    else assert.ok(Array.isArray(src) && src.length === 0,path);
    if (mapper) checkMapper(ctx,args[1],caller.count,path);
    actual[0] = watched(state,src,"source");
  } else if (custom) assert.deepEqual(Array.from(args),[big ? 42n : 42],path);
  else if (stem === "invoked-as-func") assert.equal(args.length,0,path);
  else if (big) assert.deepEqual(Array.from(args),[0n],path);
  else assert.ok(args.length === 1 && Array.isArray(args[0]) && args[0].length === 0,path);
  assert.equal(fn.name,method,path);
  let thrown;
  try {
    Reflect.apply(fn,self,actual);
  } catch (error) {
    thrown = error;
  }
  assert.equal(thrown?.constructor,raises ? ctx.Test262Error : ctx.TypeError,path);
  if (raises) assert.equal(thrown,state.error,path);
  else assert.equal(state.error,undefined,path);
  assert.deepEqual(state.log,events,path);
  caller.count++;
  throw thrown;
}

export function typedStaticPlan(row,source,harness,profile) {
  typedStaticMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  const {inside,big,mapper,method} = info;
  return ctx => {
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const roster = inside ? factoryRoster(ctx,big,true) : [];
    const calls = mapper ? 7 : 1;
    let callbacks = 0, visits = 0, current = inside ? undefined : {ctor:ctx.TypedArray,count:0};
    ctx.TypedArray[method] = new Proxy(ctx.TypedArray[method],{
      apply(fn,self,args) {
        assert.ok(current,path);
        return observeCall(ctx,info,current,fn,self,args);
      }
    });
    if (inside) ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(callbacks++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        const callback = new Proxy(args[0],{
          apply(body,receiver,pair) {
            const item = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(pair[0],item.ctor,path);
            assert.equal(pair[1].name,item.name,path);
            current = {ctor:item.ctor,count:0};
            const value = Reflect.apply(body,receiver,pair);
            assert.equal(current.count,calls,path);
            current = undefined;
            return value;
          }
        });
        return Reflect.apply(fn,self,[callback,...args.slice(1)]);
      }
    });
    return completion => {
      assert.equal(completion,undefined,path);
      if (inside) assert.deepEqual([callbacks,visits],[1,roster.length],path);
      else assert.equal(current.count,calls,path);
      if (mapper) assert.equal(ctx.getIterator,0,path);
    };
  };
}
