import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { observeHooks } from "./typed-input-hooks.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const prefix = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/object-arg\/([^/]+)\.js$/;
const actions = new Map([
  ["throws-setting-obj-to-primitive-typeerror","exoticObject"],
  ["throws-setting-obj-to-primitive","exoticThrow"],
  ["throws-setting-obj-valueof-typeerror","ordinaryObject"],
  ["throws-setting-obj-tostring","ordinaryThrow"],
  ["throws-setting-obj-valueof","directThrow"],
  ["throws-from-property","cellRead"],
  ["throws-setting-property","cellConvert"],
  ["throws-setting-symbol-property","cellSymbol"],
  ["iterating-throws","iterator"],
  ["iterator-not-callable-throws","invalid"],
  ["iterator-throws","getter"],
  ["length-is-symbol-throws","symbol"],
  ["length-throws","size"],
]);

function schedule(path) {
  const [,group,stem] = prefix.exec(path) ?? [];
  const kind = actions.get(stem);
  if (kind) return {path,kind,big:!!group,
    profile:/^(?:exotic|ordinary|direct)/.test(kind) ? "typedInputHooks" :
      kind.startsWith("cell") ? "typedInputCells" : "typedInput"};
}

export const typedInputProfile = path => schedule(path)?.profile;

export function typedInputMetadata(row,profile) {
  const info = schedule(row.path);
  assert.ok(info && info.profile === profile,row.path);
  const {big,kind,path} = info;
  const features = [...(big ? ["BigInt"] : []),
    ...(kind === "iterator" && !big ? ["generators"] : []),
    ...(kind.startsWith("exotic") ? ["Symbol.toPrimitive"] : []),
    ...(["getter","invalid"].includes(kind) ? ["Symbol.iterator"] : []),
    ...(["symbol","cellSymbol"].includes(kind) ? ["Symbol"] : []),"TypedArray"];
  const includes = ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

export function typedInputPlan(row,source,harness,profile) {
  typedInputMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const spec = schedule(row.path);
  return ctx => profile === "typedInputHooks" ? observeHooks(ctx,spec) : observe(ctx,spec);
}

// The first execution is untouched. This independent second realm
// forwards every new expression to its original constructor and
// NewTarget. Proxy wrappers let us pin exception origin and call order.
function observe(ctx,{path,kind,big}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const visits = factoryRoster(ctx,big,true);
  const cells = kind.startsWith("cell");
  const expected = ["invalid","symbol","cellSymbol"].includes(kind) ? ctx.TypeError : ctx.Test262Error;
  const count = kind === "invalid" ? 3 : 1;
  const site = kind === "getter" ? ctx.Symbol.iterator : kind === "size" ? "length" :
    kind === "cellRead" ? "2" : undefined;
  const fresh = new Set();
  let active, calls = 0, cursor = 0, defines = 0;

  function invoke(fn,self,args) {
    try {
      return Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(error.constructor,ctx.Test262Error,path);
      assert.equal(active.thrown,undefined,path);
      active.thrown = error;
      throw error;
    }
  }

  if (site !== undefined) {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        assert.equal(defines++,0,path);
        assert.equal(args[0],ctx.obj,path);
        assert.equal(args[1],site,path);
        const d = args[2];
        assert.deepEqual(Object.keys(d),["get"],path);
        d.get = new Proxy(d.get,{
          apply(method,receiver,values) {
            assert.equal(receiver,ctx.obj,path);
            assert.equal(values.length,0,path);
            active.events.push("get");
            return invoke(method,receiver,values);
          }
        });
        return Reflect.apply(fn,self,args);
      }
    });
  }

  function generator(obj) {
    assert.ok(!fresh.has(obj),path);
    fresh.add(obj);
    // Shadow on this generator's private prototype. The shared
    // generator and iterator prototypes are not modified.
    const proto = Object.getPrototypeOf(obj);
    for (const key of [ctx.Symbol.iterator,"next"]) {
      assert.ok(!Object.hasOwn(obj,key) && !Object.hasOwn(proto,key),path);
      const wrapper = new Proxy(obj[key],{
        apply(fn,self,args) {
          assert.equal(self,obj,path);
          assert.equal(args.length,0,path);
          active.events.push(key === "next" ? "next" : "open");
          const result = invoke(fn,self,args);
          if (key === "next") assert.deepEqual([result.value,result.done],[0,false],path);
          else assert.equal(result,obj,path);
          return result;
        }
      });
      Object.defineProperty(proto,key,{value:wrapper,configurable:true,writable:true});
    }
  }

  function cellPlan(obj) {
    const prepared = big && kind !== "cellSymbol";
    assert.equal(obj.length,4,path);
    for (const key of ["0","1"]) {
      assert.equal(Object.hasOwn(obj,key),prepared,path);
      assert.equal(obj[key],prepared ? 0n : undefined,path);
    }
    const d = Object.getOwnPropertyDescriptor(obj,"2");
    if (kind === "cellRead") assert.equal(typeof d.get,"function",path);
    if (kind === "cellSymbol") {
      assert.equal(typeof d.value,"symbol",path);
      assert.equal(d.value.description,"1",path);
    }
    if (kind === "cellConvert" && !fresh.has(d.value)) {
      fresh.add(d.value);
      d.value.valueOf = new Proxy(d.value.valueOf,{
        apply(fn,self,args) {
          assert.equal(self,d.value,path);
          assert.equal(args.length,0,path);
          active.events.push("valueOf");
          return invoke(fn,self,args);
        }
      });
    }
    return new Proxy(obj,{
      get(target,key) {
        active.events.push(key === ctx.Symbol.iterator ? "iterator" : key);
        return Reflect.get(target,key,target);
      }
    });
  }

  function input(obj) {
    if (kind === "iterator") return generator(obj);
    assert.equal(obj,ctx.obj,path);
    if (kind === "symbol") {
      assert.equal(typeof obj.length,"symbol",path);
      assert.equal(obj.length.description,"1",path);
    }
    if (kind === "invalid") {
      const d = Object.getOwnPropertyDescriptor(obj,ctx.Symbol.iterator);
      assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,true],path);
      if (active.calls === 0) {
        assert.equal(Object.getPrototypeOf(d.value),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(d.value),[],path);
      } else assert.equal(d.value,active.calls === 1 ? true : 42,path);
    }
  }

  function instrument(C) {
    const wrapper = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,wrapper,path);
        assert.ok(active.checking && active.calls === active.checks,path);
        assert.equal(args.length,1,path);
        input(args[0]);
        if (cells) args[0] = cellPlan(args[0]);
        active.calls++;
        try {
          Reflect.construct(target,args,target);
        } catch (error) {
          assert.equal(error.constructor,expected,path);
          if (expected === ctx.Test262Error) assert.equal(active.thrown,error,path);
          active.caught = error;
          throw error;
        }
        assert.fail(path);
      }
    });
    return wrapper;
  }

  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],expected,path);
      assert.equal(active.checking,false,path);
      active.checking = true;
      active.caught = undefined;
      const out = Reflect.apply(fn,self,args);
      assert.equal(active.caught?.constructor,expected,path);
      active.checking = false;
      assert.equal(active.calls,++active.checks,path);
      return out;
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual([...args[2]],["passthrough"],path);
      const body = new Proxy(args[0],{
        apply(method,receiver,pair) {
          const row = visits[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {events:[],calls:0,checks:0,checking:false};
          const result = Reflect.apply(method,receiver,[instrument(row.ctor),pair[1]]);
          let events = kind === "iterator" ? ["open","next","next"] : site === undefined ? [] : ["get"];
          if (cells) {
            events = ["iterator","length","0"];
            if (!big || kind !== "cellSymbol") events.push("1","2");
            if (kind === "cellRead") events.push("get");
            if (kind === "cellConvert") events.push("valueOf");
          }
          assert.deepEqual(active.events,events,path);
          assert.deepEqual([active.calls,active.checks,active.checking],[count,count,false],path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[body,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor,defines],[1,visits.length,site === undefined ? 0 : 1],path);
  };
}
