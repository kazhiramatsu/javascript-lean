// This feature is normative optional. Require it in every realm before
// applying the proof. The first run never replaces a built-in.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const fallbackRealm = "test/intl402/FallbackSymbol/per-realm.js";
const plans = new Map([
  ["test/intl402/DateTimeFormat/intl-legacy-constructed-symbol-on-unwrap.js",
    ["9db71ebea0711275589c552f06b3b41af2ca703064b62726fd4f3c071fc08dfc", "DateTimeFormat", "proxy"]],
  ["test/intl402/DateTimeFormat/intl-legacy-constructed-symbol-property.js",
    ["c24c6b41fc34f2d379c7edfa4419e59923fb7d49332e849cda28463d9299ee4b", "DateTimeFormat", "details"]],
  ["test/intl402/DateTimeFormat/intl-legacy-constructed-symbol.js",
    ["26b6f7b5564a2ba36c9bf692f70b23162583de1e5b7b5ada1866e28edd424f87", "DateTimeFormat", "some"]],
  ["test/intl402/FallbackSymbol/description.js",
    ["2d41fc0c88fe154e6441196d2163c07c69e208a4ad1f6eb2a0a86aa2aaaf37ed", "DateTimeFormat", "present"]],
  [fallbackRealm,
    ["2d62190c82c9daf3b6b13de507afad0d661e23cbf044f25bedac38eaf9e505da", "DateTimeFormat", "realm"]],
  ["test/intl402/NumberFormat/intl-legacy-constructed-symbol-on-unwrap.js",
    ["7f8ce680e2645d3363c0fd2415467a08b7f243c0dcd750808ce33b3f6c98de0b", "NumberFormat", "proxy"]],
  ["test/intl402/NumberFormat/intl-legacy-constructed-symbol-property.js",
    ["8741478c5f0322d68babd685f08a481f52d09121ed90ef742490c45c99f5ece5", "NumberFormat", "details"]],
  ["test/intl402/NumberFormat/intl-legacy-constructed-symbol.js",
    ["4b497b689246badf8ee98185b954dedacd276075199167890536fc8e3a51e67a", "NumberFormat", "some"]],
]);
const payload = "acd5c75536332833f701ca8f560eafaedf75fcdb4ae8397487015e096963b7f7";
const run = (ctx,src,path) => new Script(src,{filename:path}).runInContext(ctx,{timeout:1000});
const label = "IntlLegacyConstructedSymbol";

export function intlFallbackMetadata(row,profile) {
  const path = row.path;
  const [hash,,action] = plans.get(path) ?? [];
  assert.ok(action,path);
  assert.equal(row.sha256,hash,path);
  assert.equal(profile,action === "details" ? "intlFallbackProperty"
    : action === "realm" ? "intlFallbackRealm" : "intlFallback",path);
  const includes = action === "details" ? ["propertyHelper.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["intl-normative-optional"],includes,
      ["assert.js","sta.js",...includes]],path);
}

function ownFallback(obj,ctor,path) {
  assert.equal(Object.getPrototypeOf(obj),ctor.prototype,path);
  const symbols = Object.getOwnPropertySymbols(obj);
  assert.equal(symbols.length,1,path);
  const [key] = symbols;
  assert.equal(key.description,label,path);
  assert.equal(Symbol.keyFor(key),undefined,path);
  const inner = obj[key];
  assert.equal(Object.getPrototypeOf(inner),ctor.prototype,path);
  assert.notEqual(inner,obj,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(obj,key),
    {value:inner,writable:false,configurable:false,enumerable:false},path);
  // Legacy unwrapping cannot explain a successful brand check on the
  // hidden instance, whose own and inherited symbols omit this key.
  assert.equal(key in inner,false,path);
  assert.equal(typeof Reflect.apply(ctor.prototype.resolvedOptions,inner,[]).locale,"string",path);
  return key;
}

function requireFeature(ctx,path) {
  let symbol;
  for (const ctor of [ctx.Intl.DateTimeFormat,ctx.Intl.NumberFormat]) {
    const receiver = ctx.Object.create(ctor.prototype);
    const linked = Reflect.apply(ctor,receiver,[]);
    assert.equal(linked,receiver,path + " requires ECMA-402 legacy fallback");
    const key = ownFallback(receiver,ctor,path);
    if (symbol !== undefined) assert.equal(symbol,key,path);
    symbol = key;
  }
  return symbol;
}

function active(ctx,row,source,profile) {
  intlFallbackMetadata(row,profile);
  const path = row.path;
  assert.equal(sha256(source),row.sha256,path);
  const [,name,action] = plans.get(path);
  const symbol = requireFeature(ctx,path);
  const ctor = ctx.Intl[name];
  const binding = name === "NumberFormat" ? "fallbackNF" : "fallbackDTF";
  let other, returned, global;
  if (action === "realm") {
    // factoryHost exposes only global. This one allowed script needs a
    // value-producing evalScript, with no inherited strict directive.
    const host = Object.freeze({
      createRealm() {
        assert.equal(other,undefined,path);
        other = scriptContext({codeGeneration:{strings:false,wasm:false}});
        global = run(other,"globalThis",path);
        assert.notEqual(global.Intl,ctx.Intl,path);
        assert.equal(global.$262,undefined,path);
        const freshKey = requireFeature(global,path);
        assert.notEqual(global.Intl.DateTimeFormat,ctx.Intl.DateTimeFormat,path);
        assert.notEqual(global.Symbol,ctx.Symbol,path);
        return Object.freeze({
          global,
          evalScript(text) {
            assert.equal(returned,undefined,path);
            assert.equal(typeof text,"string",path);
            assert.equal(sha256(text),payload,path);
            returned = run(other,text,path);
            assert.equal(returned,freshKey,path);
            assert.equal(ownFallback(run(other,"fallbackDTF",path),global.Intl.DateTimeFormat,path),
              freshKey,path);
            return returned;
          },
        });
      },
    });
    Object.defineProperty(ctx,"$262",{value:host});
  }
  const check = () => {
    const select = expr => run(ctx,expr,path);
    const branded = action === "proxy" || action === "some";
    const linked = select(branded ? "newObject" : binding);
    if (branded || action === "details") assert.equal(linked,select("object"),path);
    assert.equal(ownFallback(linked,ctor,path),symbol,path);
    if (action === "proxy") {
      assert.equal(select("symbol"),symbol,path);
    } else {
      const names = select(branded ? "symbols" : "symbolProps");
      assert.equal(Object.getPrototypeOf(names),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(names),[symbol],path);
      if (!branded) assert.equal(select("fallbackSymbol"),symbol,path);
    }
    if (action === "realm") {
      assert.equal(typeof returned,"symbol",path);
      assert.equal(select("other.global"),global,path);
      assert.equal(select("otherFallbackSymbol"),returned,path);
      assert.equal(returned,symbol,path);
    }
  };
  return {action,ctor,symbol,check};
}

export function intlFallbackHost(ctx,row,source,profile) {
  assert.notEqual(row.path,fallbackRealm,"cross-realm symbol disagreement requires isolated observation");
  return active(ctx,row,source,profile).check;
}

// A second independent script run exposes the constructor receiver,
// enumeration or trapped Get, and the exact object handed to the
// resolvedOptions implementation. The first run still checks all
// original assertions without these observers.
export function traceIntlFallback(ctx,script,row,source,profile) {
  const path = row.path;
  const {action,ctor,symbol,check} = active(ctx,row,source,profile);
  const proxyCase = action === "proxy";
  const resolved = Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions");
  const proxy = Object.getOwnPropertyDescriptor(ctx,"Proxy");
  const symbols = Object.getOwnPropertyDescriptor(ctx.Object,"getOwnPropertySymbols");
  assert.equal(Object.hasOwn(ctor,"call"),false,path);
  const steps = [];
  let linked, wrapped, receiver;
  const call = new Proxy(ctor.call,{
    apply(fn,self,args) {
      assert.equal(linked,undefined,path);
      assert.equal(self,ctor,path);
      assert.equal(args.length,1,path);
      [receiver] = args;
      assert.equal(Object.getPrototypeOf(receiver),ctor.prototype,path);
      assert.deepEqual(Reflect.ownKeys(receiver),[],path);
      steps.push("chain");
      linked = Reflect.apply(fn,self,args);
      assert.equal(linked,receiver,path);
      return linked;
    },
  });
  try {
    Object.defineProperty(ctor,"call",{value:call,configurable:true});
    if (proxyCase) {
      const construct = new Proxy(proxy.value,{
        construct(fn,args) {
          assert.equal(wrapped,undefined,path);
          assert.equal(args.length,2,path);
          const [target,handler] = args;
          assert.equal(target,linked,path);
          assert.deepEqual(Reflect.ownKeys(handler),["get"],path);
          steps.push("proxy");
          handler.get = new Proxy(handler.get,{
            apply(trap,self,xs) {
              assert.equal(self,handler,path);
              assert.equal(xs.length,3,path);
              assert.equal(xs[0],target,path);
              assert.equal(xs[1],symbol,path);
              assert.equal(xs[2],wrapped,path);
              steps.push("get");
              const result = Reflect.apply(trap,self,xs);
              assert.equal(result,target[symbol],path);
              return result;
            },
          });
          wrapped = Reflect.construct(fn,args);
          return wrapped;
        },
      });
      Object.defineProperty(ctx,"Proxy",{...proxy,value:construct});
      const method = new Proxy(resolved.value,{
        apply(fn,self,args) {
          assert.equal(self,wrapped,path);
          assert.equal(args.length,0,path);
          steps.push("resolve");
          const record = Reflect.apply(fn,self,args);
          assert.equal(typeof record.locale,"string",path);
          assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
          steps.push("done");
          return record;
        },
      });
      Object.defineProperty(ctor.prototype,"resolvedOptions",{...resolved,value:method});
    } else {
      const enumerate = new Proxy(symbols.value,{
        apply(fn,self,args) {
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],linked,path);
          steps.push("symbols");
          const result = Reflect.apply(fn,self,args);
          assert.deepEqual(Array.from(result),[symbol],path);
          return result;
        },
      });
      Object.defineProperty(ctx.Object,"getOwnPropertySymbols",{...symbols,value:enumerate});
    }
    if (action === "realm") failsLastComparison(ctx,script,path);
    else {
      const result = script.runInContext(ctx,{timeout:1500});
      assert.equal(result,action === "details" ? true : undefined,path);
    }
  } finally {
    Reflect.deleteProperty(ctor,"call");
    if (proxyCase) {
      Object.defineProperty(ctx,"Proxy",proxy);
      Object.defineProperty(ctor.prototype,"resolvedOptions",resolved);
    } else {
      Object.defineProperty(ctx.Object,"getOwnPropertySymbols",symbols);
    }
  }
  assert.deepEqual(steps,proxyCase ? ["chain","proxy","resolve","get","done"] : ["chain","symbols"],path);
  check();
  if (proxyCase) assert.equal(run(ctx,"proxy",path),wrapped,path);
  assert.equal(ownFallback(linked,ctor,path),symbol,path);
}

function failsLastComparison(ctx,script,path) {
  const proto = run(ctx,"Test262Error.prototype",path);
  const message = "%Intl%.[[FallbackSymbol]] should be different per-realm " +
    "Expected SameValue(«Symbol("+label+")», «Symbol("+label+")») to be false";
  assert.throws(()=>script.runInContext(ctx,{timeout:1500}),error=>
    Object.getPrototypeOf(error) === proto && error.message === message,path);
}

// Node's vm contexts have different constructors and the same fallback
// symbol. A different host result must trigger a fresh review.
export function observeFallbackDifference(row,source,harness,mode) {
  const profile = "intlFallbackRealm";
  const {path} = row;
  intlFallbackMetadata(row,profile);
  assert.ok(row.modes.includes(mode),path);
  const script = new Script((mode === "strict" ? '"use strict";\n' : "")+source,{filename:path});
  const init = () => {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const file of row.harness) run(ctx,harness.get(file),file);
    return ctx;
  };
  const ctx = init();
  const {check} = active(ctx,row,source,profile);
  failsLastComparison(ctx,script,path);
  check();
  traceIntlFallback(init(),script,row,source,profile);
  return 1;
}
