import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const root = /^test\/built-ins\/TypedArray\/prototype\/join\/(BigInt\/)?(.*)\.js$/;
const kinds = new Map([
  ["custom-separator-result-from-tostring-on-each-simple-value","custom"],
  ["result-from-tostring-on-each-simple-value","simple"],
  ["empty-instance-empty-string","empty"],
  ["return-abrupt-from-separator","throw"],
  ["return-abrupt-from-separator-symbol","symbol"],
]);

function plan(path) {
  const match = root.exec(path);
  if (!match) return;
  const kind = kinds.get(match[2]);
  if (kind) return {path,big:!!match[1],kind,profile:"typedJoin"};
}

export const typedJoinProfile = path => plan(path)?.profile;

export function typedJoinMetadata(row,profile) {
  const {path} = row, info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const features = [...(info.big ? ["BigInt"] : []),
    ...(info.kind === "symbol" ? ["Symbol"] : []),"TypedArray"];
  const includes = ["testTypedArray.js"];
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
      assert.deepEqual(Array.from(view),cells,path);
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

function observe(ctx,info) {
  const {path,big,kind} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  const cells = ["simple","custom"].includes(kind) ? [1,0,2,3,42,127].map(big ? BigInt : Number) : [];
  let ran = 0, visits = 0, active;
  const proto = ctx.TypedArray.prototype;
  proto.join = new Proxy(proto.join,{
    apply(fn,self,args) { return invoke(ctx,active,fn,self,args); }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(ran++,0,path);
      assert.equal(args.length,1,path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          assert.equal(active,undefined,path);
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,kind,cells,C:row.ctor,phase:"input",count:0,calls:calls(ctx,kind)};
          const result = Reflect.apply(body,receiver,inputs(active,pair[1]));
          assert.equal(active.phase,"ready",path);
          assert.equal(active.count,active.calls.length,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([ran,visits],[1,roster.length],path);
  };
}

export function typedJoinPlan(row,source,harness,profile) {
  typedJoinMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  return ctx => observe(ctx,info);
}
