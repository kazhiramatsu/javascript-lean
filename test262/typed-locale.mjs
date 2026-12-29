import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { observeFormat } from "./typed-locale-format.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/toLocaleString\/(BigInt\/)?([^/]+)\.js$/;
const failure = /^return-abrupt-from-(first|next)element-(tolocalestring|tostring|valueof)$/;

function scenario(path) {
  const [,family,stem] = directory.exec(path) ?? [];
  const big = !!family, profile = "typedLocale";
  if (stem === "empty-instance-returns-empty-string") return {big,path,profile,count:0};
  if (stem === "get-length-uses-internal-arraylength" || stem === "return-result")
    return {big,path,profile:"typedLocaleFormat",length:stem !== "return-result"};
  const hook = /^calls-(tolocalestring|tostring|valueof)-from-each-value$/.exec(stem);
  if (hook) return {big,path,site:hook[1],
    profile:hook[1] === "tolocalestring" ? "typedLocaleCapture" : "typedLocaleTag"};
  const hit = failure.exec(stem);
  if (hit) return {big,path,profile,count:hit[1] === "first" ? 1 : 2,site:hit[2]};
}

export const typedLocaleProfile = path => scenario(path)?.profile;

export function typedLocaleMetadata(row,profile) {
  const info = scenario(row.path);
  assert.ok(info && info.profile === profile,row.path);
  const features = [...(info.big ? ["BigInt"] : []),"TypedArray"];
  const includes = profile === "typedLocaleCapture" ? ["testTypedArray.js","compareArray.js"] : ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedLocalePlan(row,source,harness,profile) {
  const {path} = row;
  typedLocaleMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const info = scenario(path);
  return (ctx,mode) => profile === "typedLocale" ? observe(ctx,info) : observeFormat(ctx,info,mode);
}

// A second realm monitors the hooks installed by the test body. Retain
// the actual primitive receiver and throw object across all boundaries.
function observe(ctx,{path,big,count,site}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  const proto = (big ? ctx.BigInt : ctx.Number).prototype;
  const native = proto.toLocaleString;
  const expected = !count ? [] : big ? [42n,0n] : [42,0];
  let calls = 0, cursor = 0, current;

  function effect(fn,self,args) {
    assert.equal(current.phase,"inside",path);
    assert.equal(ctx.calls,current.counter,path);
    current.counter++;
    let result;
    try {
      result = Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(error.constructor,ctx.Test262Error,path);
      assert.equal(ctx.calls,count,path);
      assert.equal(current.counter,count,path);
      current.failed = error;
      throw error;
    }
    assert.equal(result,undefined,path);
    assert.equal(ctx.calls,1,path);
    assert.equal(count,2,path);
    return result;
  }

  function hook(fn,self,args) {
    assert.equal(current.phase,"inside",path);
    assert.ok(current.visits < count,path);
    assert.equal(current.counter,current.visits,path);
    assert.equal(self,expected[current.visits++],path);
    if (args.length) assert.deepEqual([...args],[undefined,undefined],path);
    if (site === "tolocalestring") return effect(fn,self,args);
    const obj = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.notEqual(obj,current.previous,path);
    current.previous = obj;
    const fallback = site === "valueof";
    if (fallback) {
      assert.ok(Object.hasOwn(obj,"toString"),path);
      assert.equal(obj.toString,undefined,path);
    }
    const key = fallback ? "valueOf" : "toString";
    assert.ok(Object.hasOwn(obj,key),path);
    obj[key] = new Proxy(obj[key],{
      apply(callback,receiver,values) {
        assert.equal(receiver,obj,path);
        assert.equal(values.length,0,path);
        return effect(callback,receiver,values);
      }
    });
    return obj;
  }

  const ta = ctx.TypedArray.prototype;
  ta.toLocaleString = new Proxy(ta.toLocaleString,{
    apply(fn,self,args) {
      assert.equal(current.phase,count ? "guarded" : "ready",path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),current.ctor.prototype,path);
      assert.deepEqual(Array.from(self),expected,path);
      current.phase = "inside";
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } catch (error) {
        assert.ok(count && current.failed,path);
        assert.equal(error,current.failed,path);
        assert.deepEqual([current.visits,current.counter],[count,count],path);
        current.phase = "thrown";
        throw error;
      }
      assert.equal(count,0,path);
      assert.equal(result,"",path);
      current.phase = "observed";
      return result;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.ok(count,path);
      assert.equal(current.phase,"ready",path);
      assert.equal(args[0],ctx.Test262Error,path);
      current.phase = "guarded";
      const result = Reflect.apply(fn,self,args);
      assert.equal(current.phase,"thrown",path);
      current.phase = "observed";
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(current.phase,"observed",path);
      const ref = count || "";
      assert.deepEqual([args[0],args[1]],[ref,ref],path);
      current.phase = "checked";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      assert.equal(proto.toLocaleString !== native,!!count,path);
      proto.toLocaleString = new Proxy(proto.toLocaleString,{apply:hook});
      const visit = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          current = {phase:"new",visits:0,counter:0,ctor:pair[0]};
          const make = new Proxy(pair[1],{
            apply(factory,that,input) {
              assert.equal(current.phase,"new",path);
              assert.equal(input.length,1,path);
              if (count) assert.deepEqual(Array.from(input[0]),expected,path);
              else assert.equal(input[0],0,path);
              const value = Reflect.apply(factory,that,input);
              current.phase = "ready";
              return value;
            }
          });
          const result = Reflect.apply(body,receiver,[pair[0],make]);
          assert.deepEqual([current.visits,current.counter,current.phase],[count,count,"checked"],path);
          current = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[visit]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
