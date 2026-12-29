import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);


const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
const paths = /^test\/built-ins\/TypedArray\/prototype\/(indexOf|lastIndexOf|includes)\/(BigInt\/)?([^/]+)\.js$/;

function plan(path) {
  const m = paths.exec(path);
  if (!m) return;
  const [,method,kind,name] = m;
  const big = !!kind, boolean = method === "includes";
  const miss = boolean ? "false" : "minus-one";
  const direct = name === "get-length-uses-internal-arraylength";
  const symbol = name === "return-abrupt-tointeger-fromindex-symbol";
  const detach = name === "detached-buffer-during-fromIndex-returns-"+miss+"-for-zero" ||
    name === "detached-buffer-during-fromIndex-returns-"+(boolean ? "true" : "minus-one")+"-for-undefined";
  const nan = !big && name === (boolean ? "samevaluezero" : "strict-comparison");
  if (!direct && !symbol && !detach && !nan && ![
    "fromIndex-infinity","fromIndex-minus-zero","length-zero-returns-"+miss,
    "return-abrupt-tointeger-fromindex","search-found-returns-"+(boolean ? "true" : "index"),
    "search-not-found-returns-"+miss,"tointeger-fromindex",
    ...(!boolean ? ["no-arg"] : []),
    ...(boolean && !big ? ["searchelement-not-integer"] : []),
    ...(method === "lastIndexOf" ? [] : ["fromIndex-equal-or-greater-length-returns-"+miss]),
  ].includes(name)) return;
  const profile = nan ? "typedSearchNaN" : detach ? "typedSearchDetach" : "typedSearch";
  return {path,method,big,name,direct,symbol,detach,nan,profile};
}

export const typedSearchProfile = path => plan(path)?.profile;

export function typedSearchMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {big,symbol,detach} = info;
  const features = [...(detach ? ["align-detached-buffer-semantics-with-web-reality"] : []),
    ...(big ? ["BigInt"] : []),...(symbol ? ["Symbol"] : []),"TypedArray"];
  const extra = detach ? ["detachArrayBuffer.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js",...extra],[...helpers.keys(),...extra]],path);
}

function numbered(view,size) {
  return Array.from({length:size},(_,i) => view[i]);
}

function shadow(object,configurable,path) {
  assert.deepEqual(Object.getOwnPropertyDescriptor(object,"length"),
    {value:0,writable:false,enumerable:false,configurable},path);
}

function valueHook(object,state,offset,path) {
  if (object === null || typeof object !== "object") return () => {};
  const saved = Object.getOwnPropertyDescriptor(object,"valueOf");
  const proxy = new Proxy(object.valueOf,{
    apply(fn,self,args) {
      assert.equal(self,object,path);
      assert.equal(args.length,0,path);
      assert.ok(offset,path);
      assert.equal(++state.count,1,path);
      state.active = true;
      try {
        return state.answer = Reflect.apply(fn,self,args);
      } catch (error) {
        state.error = error;
        throw error;
      } finally {
        state.active = false;
      }
    }
  });
  Object.defineProperty(object,"valueOf",{value:proxy,configurable:true});
  return () => {
    if (saved) Object.defineProperty(object,"valueOf",saved);
    else delete object.valueOf;
  };
}

// Capture the conversion result once. A detached view has no indexed
// properties even though the bounded loop still has its original length.
function invoke(ctx,info,sizeOf,state,fn,self,args) {
  const {path,name,direct,method,detach,symbol} = info;
  assert.equal(self,state.view,path);
  const cells = state.cells, n = cells.length;
  assert.equal(sizeOf(self),n,path);
  assert.deepEqual(numbered(self,n),cells,path);
  if (direct) {
    shadow(ctx.TypedArray.prototype,true,path);
    shadow(state.ctor.prototype,false,path);
    shadow(self,false,path);
  }
  const offset = args[1];
  const convert = state.conversion = {count:0,active:false,released:false};
  const object = offset !== null && typeof offset === "object";
  if (method === "includes" && name === "length-zero-returns-false") {
    assert.equal(n,0,path);
    assert.equal(args.length,[1,0,2][state.calls],path);
    if (state.calls === 0) assert.equal(args[0],0,path);
    if (state.calls === 2) assert.equal(args[0],info.big ? 0n : 0,path);
  } else if (method === "includes" && info.nan) {
    // The first two probes search for undefined via omission and via
    // an explicit argument. The float-only pass searches for NaN.
    const first = state.round === 0;
    assert.equal(args.length,first && state.calls === 0 ? 0 : 1,path);
    if (first && state.calls < 2) assert.equal(args[0],undefined,path);
    if (!first) assert.ok(Number.isNaN(args[0]),path);
  } else assert.equal(args.length === 0,name === "no-arg",path);
  assert.ok(args.length <= 2,path);
  if (object && !detach) assert.equal(offset,name === "tointeger-fromindex" ? ctx.obj : ctx.fromIndex,path);
  if (symbol) assert.equal(offset,ctx.fromIndex,path);
  if (detach) assert.ok(object,path);
  const restore = valueHook(offset,convert,true,path);
  const restoreNeedle = valueHook(args[0],convert,false,path);
  let result, thrown;
  try {
    result = Reflect.apply(fn,self,args);
  } catch (error) {
    thrown = error;
  } finally {
    restoreNeedle();
    restore();
  }
  assert.equal(convert.count,Number(object && n !== 0),path);
  assert.equal(convert.released,detach,path);
  assert.equal(self.buffer.detached,detach,path);
  assert.equal(sizeOf(self),detach ? 0 : n,path);
  if (!detach) assert.deepEqual(numbered(self,n),cells,path);
  state.calls++;
  if (symbol || name === "return-abrupt-tointeger-fromindex") {
    assert.equal(thrown?.constructor,symbol ? ctx.TypeError : ctx.Test262Error,path);
    if (!symbol) assert.equal(thrown,convert.error,path);
    throw thrown;
  }
  assert.equal(thrown,undefined,path);
  if (object && n !== 0) assert.equal(convert.answer,detach ? 0 : 1,path);
  const actual = args.slice();
  if (object) actual[1] = convert.answer;
  const expected = Reflect.apply(Array.prototype[method],detach ? new Array(n) : cells,actual);
  assert.equal(result,expected,path);
  return result;
}

export function typedSearchPlan(row,source,harness,profile) {
  typedSearchMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  const {big,method,direct,detach,name,nan} = info;
  if (detach) assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
  const code = source.replace(/\/\*[^]*?\*\/|\/\/[^\r\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'/g," ");
  const counts = code.split(/\btestWith(?:BigInt)?TypedArrayConstructors\s*\(/g).slice(1)
    .map(block => block.match(/\bassert\s*\.\s*(?:throws|sameValue)\s*\(/g)?.length);
  assert.equal(counts.length,nan && method === "includes" ? 2 : 1,path);
  assert.ok(counts.every(x => x > 0),path);
  return ctx => {
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const first = factoryRoster(ctx,big,direct,detach);
    const second = counts.length === 2 ? first.filter(x => x.ctor.name.startsWith("Float")) : [];
    const roster = first.concat(second);
    const proto = ctx.TypedArray.prototype;
    const length = Object.getOwnPropertyDescriptor(proto,"length").get;
    const sizeOf = view => Reflect.apply(length,view,[]);
    let callbacks = 0, visits = 0, releases = 0, current;
    proto[method] = new Proxy(proto[method],{
      apply(fn,self,args) {
        return invoke(ctx,info,sizeOf,current,fn,self,args);
      }
    });
    if (detach) ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
      apply(fn,self,args) {
        const {view,conversion} = current;
        assert.ok(conversion.active && !conversion.released,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],view.buffer,path);
        assert.equal(view.buffer.detached,false,path);
        const value = Reflect.apply(fn,self,args);
        assert.equal(view.buffer.detached,true,path);
        conversion.released = true;
        releases++;
        return value;
      }
    });
    ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        const index = callbacks++;
        assert.ok(index < counts.length,path);
        const queries = counts[index];
        assert.equal(visits,index === 0 ? 0 : first.length,path);
        assert.equal(args.length,index === 1 ? 2 : detach ? 4 : direct ? 3 : 1,path);
        if (index === 1) {
          assert.equal(args[1],ctx.floatArrayConstructors,path);
          assert.deepEqual(Array.from(args[1]),Array.from(new Set(second.map(x => x.ctor))),path);
        }
        if (detach || direct) assert.equal(args[1],null,path);
        if (detach) assert.equal(args[2],null,path);
        if (detach || direct) assert.deepEqual(Array.from(args.at(-1)),[detach ? "immutable" : "passthrough"],path);
        const callback = new Proxy(args[0],{
          apply(body,receiver,pair) {
            const [C,make] = pair;
            const item = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(C,item.ctor,path);
            assert.equal(make.name,item.name,path);
            const state = current = {ctor:C,calls:0,round:index};
            let factories = 0, created = 0, input;
            const factory = new Proxy(make,{
              apply(original,self,xs) {
                assert.equal(factories++,0,path);
                assert.equal(xs.length,1,path);
                const raw = xs[0];
                state.cells = typeof raw === "number" ? Array(raw).fill(big ? 0n : 0) : Array.from(raw);
                if (nan) {
                  const floating = C.name.startsWith("Float");
                  state.cells = state.cells.map(x => {
                    if (x === undefined || Number.isNaN(x)) return floating ? NaN : 0;
                    return !floating && x === 0 ? 0 : x;
                  });
                }
                return input = Reflect.apply(original,self,xs);
              }
            });
            const ctor = new Proxy(C,{
              construct(fn,xs) {
                if (created++ === 0 && name === "no-arg") {
                  assert.equal(xs.length,0,path);
                  assert.equal(factories,0,path);
                  state.cells = [];
                } else {
                  assert.equal(xs.length,1,path);
                  assert.equal(factories,1,path);
                  assert.equal(xs[0],input,path);
                }
                const view = state.view = Reflect.construct(fn,xs,fn);
                assert.equal(Object.getPrototypeOf(view),C.prototype,path);
                assert.equal(sizeOf(view),state.cells.length,path);
                assert.deepEqual(numbered(view,state.cells.length),state.cells,path);
                return view;
              }
            });
            const value = Reflect.apply(body,receiver,[ctor,factory]);
            assert.deepEqual([factories,created,state.calls],[1,name === "no-arg" ? 2 : 1,queries],path);
            current = undefined;
            return value;
          }
        });
        return Reflect.apply(fn,self,[callback,...args.slice(1)]);
      }
    });
    return completion => {
      assert.equal(completion,undefined,path);
      assert.deepEqual([callbacks,visits,releases],[counts.length,roster.length,detach ? roster.length : 0],path);
      return detach ? releases : undefined;
    };
  };
}
