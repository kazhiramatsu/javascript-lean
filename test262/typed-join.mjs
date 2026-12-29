import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
const root = /^test\/built-ins\/TypedArray\/prototype\/join\/(BigInt\/)?(.*)\.js$/;
const kinds = new Map([
  ["custom-separator-result-from-tostring-on-each-simple-value","custom"],
  ["result-from-tostring-on-each-simple-value","simple"],
  ["empty-instance-empty-string","empty"],
  ["return-abrupt-from-separator","throw"],
  ["return-abrupt-from-separator-symbol","symbol"],
]);

const internal = /^test\/built-ins\/TypedArray\/prototype\/(join|slice)\/(BigInt\/)?(.*)\.js$/;

function plan(path) {
  const item = internal.exec(path);
  if (item && item[3] === (item[1] === "slice" ? "arraylength-internal" : "get-length-uses-internal-arraylength")) {
    return {path,big:!!item[2],kind:item[1],profile:"typedInternal"};
  }
  const match = root.exec(path);
  if (!match) return;
  if (match[2] === "detached-buffer-during-fromIndex-returns-single-comma") {
    return {path,big:!!match[1],kind:"detach",profile:"typedJoinDetach"};
  }
  const kind = kinds.get(match[2]);
  if (kind) return {path,big:!!match[1],kind,profile:"typedJoin"};
}

export const typedJoinProfile = path => plan(path)?.profile;

export function typedJoinMetadata(row,profile) {
  const {path} = row, info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const features = [...(info.kind === "detach" ? ["align-detached-buffer-semantics-with-web-reality"] : []),
    ...(info.big ? ["BigInt"] : []),
    ...(info.kind === "symbol" ? ["Symbol"] : []),"TypedArray"];
  const includes = ["testTypedArray.js",...(info.kind === "detach" ? ["detachArrayBuffer.js"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

const objectTag = {name:"toString",text:"[object Object]",inherited:true};
const customText = {name:"toString",text:"foo"};
const fallbackText = {name:"valueOf",text:"bar"};
const throws = {name:"toString",abrupt:true};

function calls(ctx,kind) {
  if (kind === "symbol") return [[ctx.s]];
  if (kind === "throw") return [[throws]];
  if (kind === "empty") return [[],["test262"]];
  if (kind === "simple") return [[]];
  return [",",undefined,null,",,",0,""," a b c ",objectTag,true,customText,fallbackText,
    false,-1,-0].map(arg => [arg]);
}

function inputs(state,make) {
  const {path,C,cells} = state;
  const wrapped = new Proxy(make,{
    apply(fn,self,args) {
      assert.equal(state.phase,"input",path);
      assert.equal(args.length,1,path);
      if (cells.length) {
        assert.ok(Array.isArray(args[0]),path);
        assert.deepEqual(Array.from(args[0]),cells,path);
      } else {
        assert.equal(args[0],0,path);
      }
      state.input = Reflect.apply(fn,self,args);
      state.phase = "build";
      return state.input;
    }
  });
  const ctor = new Proxy(C,{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,ctor,path);
      assert.equal(state.phase,"build",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],state.input,path);
      const view = Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      if (state.lengthGetter) {
        assert.equal(Reflect.apply(state.lengthGetter,view,[]),cells.length,path);
        assert.deepEqual(cells.map((_,i) => view[i]),cells,path);
      } else {
        assert.deepEqual(Array.from(view),cells,path);
      }
      state.view = view;
      state.phase = "ready";
      return view;
    }
  });
  return [ctor,wrapped];
}

function invoke(ctx,state,fn,self,args) {
  const {calls,path,view,cells,kind} = state;
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  const expected = calls[state.count++];
  assert.equal(args.length,expected.length,path);
  const x = args[0], want = expected[0];
  const object = want !== null && typeof want === "object";
  let restore, first;
  let count = 0;
  if (object) {
    assert.ok(x && typeof x === "object",path);
    if (want.abrupt) assert.equal(x,ctx.obj,path);
    assert.equal(Object.hasOwn(x,want.name),!want.inherited,path);
    if (want === fallbackText) {
      assert.ok(Object.hasOwn(x,"toString"),path);
      assert.equal(x.toString,undefined,path);
    }
    const method = x[want.name];
    restore = () => want.inherited ? Reflect.deleteProperty(x,want.name) : (x[want.name] = method);
    x[want.name] = new Proxy(method,{
      apply(target,receiver,actual) {
        assert.equal(receiver,x,path);
        assert.equal(actual.length,0,path);
        count++;
        try {
          const result = Reflect.apply(target,receiver,actual);
          assert.equal(result,want.text,path);
          return result;
        } catch (e) {
          first = e;
          throw e;
        }
      }
    });
  } else {
    assert.equal(x,want,path);
    if (kind === "symbol") {
      assert.equal(typeof x,"symbol",path);
      assert.equal(x.description,"",path);
    }
  }
  let result, failed;
  try {
    result = Reflect.apply(fn,self,args);
  } catch (e) {
    failed = e;
  } finally {
    restore?.();
  }
  assert.equal(count,object ? 1 : 0,path);
  assert.deepEqual(Array.from(view),cells,path);
  if (kind === "symbol" || kind === "throw") {
    assert.equal(failed?.constructor,kind === "symbol" ? ctx.TypeError : ctx.Test262Error,path);
    if (kind === "throw") assert.equal(failed,first,path);
    throw failed;
  }
  assert.equal(failed,undefined,path);
  const sep = object ? want.text : x === undefined ? "," : String(x);
  assert.equal(result,cells.map(String).join(sep),path);
  return result;
}

function detached(state,fn,self,args) {
  const {path,view} = state;
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  assert.equal(args.length,1,path);
  assert.equal(state.count++,0,path);
  const sep = args[0];
  assert.ok(Object.hasOwn(sep,"toString"),path);
  const original = sep.toString;
  sep.toString = new Proxy(original,{
    apply(method,receiver,actual) {
      assert.equal(receiver,sep,path);
      assert.equal(actual.length,0,path);
      assert.equal(state.phase,"invoke",path);
      state.phase = "detach";
      const result = Reflect.apply(method,receiver,actual);
      assert.equal(result,",",path);
      assert.equal(state.phase,"detached",path);
      state.phase = "returned";
      return result;
    }
  });
  state.phase = "invoke";
  let result;
  try {
    result = Reflect.apply(fn,self,args);
  } finally {
    sep.toString = original;
  }
  assert.equal(state.phase,"returned",path);
  assert.equal(view.buffer.detached,true,path);
  assert.equal(view.length,0,path);
  assert.equal(result,",,",path);
  state.phase = "ready";
  return result;
}

function observe(ctx,info) {
  const {path,big,kind} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const detaches = kind === "detach";
  const roster = factoryRoster(ctx,big,false,detaches);
  const cells = detaches ? [1,2,3].map(big ? BigInt : Number) :
    ["simple","custom"].includes(kind) ? [1,0,2,3,42,127].map(big ? BigInt : Number) : [];
  let ran = 0, visits = 0, active;
  const proto = ctx.TypedArray.prototype;
  if (detaches) ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      assert.equal(active.phase,"detach",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],active.view.buffer,path);
      assert.equal(args[0].detached,false,path);
      assert.deepEqual(Array.from(active.view),cells,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(args[0].detached,true,path);
      active.phase = "detached";
      return result;
    }
  });
  proto.join = new Proxy(proto.join,{
    apply(fn,self,args) {
      if (detaches) return detached(active,fn,self,args);
      return invoke(ctx,active,fn,self,args);
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(ran++,0,path);
      assert.equal(args.length,detaches ? 4 : 1,path);
      if (detaches) {
        assert.equal(args[1],null,path);
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          assert.equal(active,undefined,path);
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,kind,cells,C:row.ctor,phase:"input",count:0,calls:detaches ? [[]] : calls(ctx,kind)};
          const result = Reflect.apply(body,receiver,inputs(active,pair[1]));
          assert.equal(active.phase,"ready",path);
          assert.equal(active.count,active.calls.length,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([ran,visits],[1,roster.length],path);
  };
}

// The source shadows the receiver and both prototypes. The observer
// keeps a private copy of the old intrinsic getter for control reads.
function observeInternal(ctx,info) {
  const {path,big,kind} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,true);
  const cells = [42,43].map(big ? BigInt : Number);
  const proto = ctx.TypedArray.prototype;
  const lengthGetter = Object.getOwnPropertyDescriptor(proto,"length").get;
  let ran = 0, visits = 0, shared = 0, active;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [target,key,desc] = args;
      assert.equal(args.length,3,path);
      assert.equal(key,"length",path);
      assert.equal(desc,ctx.desc,path);
      assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
      assert.equal(typeof desc.get,"function",path);
      if (active) {
        assert.equal(active.phase,"ready",path);
        assert.equal(target,active.defines === 0 ? active.C.prototype : active.view,path);
        active.defines++;
      } else {
        assert.equal(shared++,0,path);
        assert.equal(target,proto,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,target,path);
      const actual = Object.getOwnPropertyDescriptor(target,key);
      assert.equal(actual.get,desc.get,path);
      assert.equal(actual.set,undefined,path);
      assert.equal(actual.configurable,target === proto,path);
      assert.equal(actual.enumerable,false,path);
      assert.equal(ctx.getCalls,0,path);
      return result;
    }
  });
  proto[kind] = new Proxy(proto[kind],{
    apply(fn,self,args) {
      assert.equal(active.defines,2,path);
      assert.equal(active.phase,"ready",path);
      assert.equal(self,active.view,path);
      assert.equal(args.length,0,path);
      assert.equal(ctx.getCalls,0,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(ctx.getCalls,0,path);
      assert.deepEqual(cells.map((_,i) => self[i]),cells,path);
      if (kind === "slice") {
        assert.notEqual(result,self,path);
        assert.equal(Object.getPrototypeOf(result),active.C.prototype,path);
        assert.notEqual(result.buffer,self.buffer,path);
        assert.equal(Reflect.apply(lengthGetter,result,[]),cells.length,path);
        assert.deepEqual(cells.map((_,i) => result[i]),cells,path);
        assert.equal(Object.hasOwn(result,"2"),false,path);
      } else {
        assert.equal(result,cells.map(String).join(","),path);
      }
      active.phase = "checked";
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(ran++,0,path);
      assert.equal(shared,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          assert.equal(active,undefined,path);
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,C:row.ctor,cells,kind,lengthGetter,phase:"input",defines:0};
          const result = Reflect.apply(body,receiver,inputs(active,pair[1]));
          assert.equal(active.phase,"checked",path);
          assert.equal(ctx.getCalls,0,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([ran,shared,visits,ctx.getCalls],[1,1,roster.length,0],path);
  };
}

export function typedJoinPlan(row,source,harness,profile) {
  typedJoinMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  if (info.kind === "detach") assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
  return ctx => info.profile === "typedInternal" ? observeInternal(ctx,info) : observe(ctx,info);
}
