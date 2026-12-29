import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/types/reference/get-value-prop-base-primitive-realm.js",{"sha256":"f962247e8a0fc941e6d8e10c88bbc9e2077038c2b3e69945e12bddd92c4f33dd","profile":"referencePrimitiveRealm","kind":"read","probes":4}],
  ["test/language/types/reference/get-value-prop-base-primitive.js",{"sha256":"4b4ce58265dfb6988477041cbfe8124342c7596691ff5e0637c22b6df9821bb4","profile":"referencePrimitive","kind":"read","probes":4}],
  ["test/language/types/reference/put-value-prop-base-primitive-realm.js",{"sha256":"6004b7450e2b115370c2dbe711cd8bf9c566643ca8111cd9871b356d84caae6b","profile":"referencePrimitiveRealm","kind":"write","probes":4}],
  ["test/language/types/reference/put-value-prop-base-primitive.js",{"sha256":"74c58487c9f371b8ae80fba98b086e2cbced55a78da1a2f1d84f7bcb5522adf5","profile":"referencePrimitive","kind":"write","probes":4}],
]);

const local = "referencePrimitive";
const other = "referencePrimitiveRealm";
const profiles = new Map([local,other].map(p => [p,{flags:[],modes:["sloppy","strict"]}]));
const {verifyEval: checked, requireSource, trace} = pinned(cases,profiles);
const names = ["Number","String","Boolean","Symbol"];
const counters = ["numberCount","stringCount","booleanCount","symbolCount"];
const labels = ["number prototype","string prototype","Boolean prototype","Symbol prototype"];

export function verifyEval(row,profile,harness) {
  if (!profiles.has(profile)) return false;
  assert.equal(checked(row,profile,harness),false,row.path);
  const features = profile === other ? ["cross-realm","Symbol"] : ["Symbol"];
  if (cases.get(row.path).kind === "write") features.push("Proxy");
  assert.deepEqual(row.features,features,row.path);
  // Code generation in the caller is always disabled.
  return false;
}

function snapshot(ctx,path) {
  const root = ctx.Object.prototype;
  const protos = names.map(name => ctx[name].prototype);
  for (const proto of protos) {
    assert.equal(Object.getPrototypeOf(proto),root,path);
    assert.equal("test262" in proto,false,path);
  }
  assert.equal("value" in ctx,false,path);
  return {ctx,root,protos,original:ctx.eval};
}

function surroundings(ctx,row,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const own = snapshot(ctx,path);
  let foreign;
  let calls = 0;
  assert.equal("$262" in ctx,false,path);
  if (spec.profile === other) {
    const host = Object.freeze({
      __proto__:null,
      createRealm(...args) {
        assert.equal(args.length,0,path);
        assert.equal(++calls,1,path);
        // Only the authenticated two foreign-realm tests reach this branch.
        requireSource(row,spec,source);
        const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
        const global = new Script("globalThis").runInContext(fresh,{timeout:1000});
        foreign = snapshot(global,path);
        assert.notEqual(own.original,foreign.original,path);
        assert.notEqual(own.root,foreign.root,path);
        return Object.freeze({__proto__:null,global});
      }
    });
    Object.setPrototypeOf(host.createRealm,null);
    Object.freeze(host.createRealm);
    Object.defineProperty(ctx,"$262",{value:host});
  }
  return () => {
    assert.equal(calls,spec.profile === other ? 1 : 0,path);
    expectData(path,ctx,"eval",own.original,true,false,true);
    assert.equal("value" in ctx,false,path);
    if (foreign) {
      expectData(path,ctx,"other",foreign.ctx,true,true,false);
      expectData(path,foreign.ctx,"eval",foreign.original,true,false,true);
      for (const proto of own.protos) {
        assert.equal(Object.getPrototypeOf(proto),own.root,path);
        assert.equal("test262" in proto,false,path);
      }
      for (const key of ["spy",...counters]) assert.equal(key in foreign.ctx,false,path);
    } else assert.equal("other" in ctx,false,path);
    return foreign ?? own;
  };
}

// A second fresh realm records the exact arguments to the original
// trap functions. The primary run keeps the original Proxy constructor.
function capture(ctx,path) {
  const calls = [], proxies = [];
  const constructor = ctx.Proxy;
  ctx.Proxy = new Proxy(constructor,{
    construct(fn,args) {
      assert.equal(args.length,2,path);
      assert.equal(proxies.length,calls.length,path);
      const [target,handler] = args;
      const trap = handler.set;
      const index = proxies.length;
      assert.equal(typeof trap,"function",path);
      assert.equal(Object.getPrototypeOf(target),ctx.Object.prototype,path);
      assert.equal(Object.getPrototypeOf(trap),ctx.Function.prototype,path);
      handler.set = new Proxy(trap,{
        apply(f,self,params) {
          assert.equal(index,calls.length,path);
          assert.equal(self,handler,path);
          assert.equal(params.length,4,path);
          const [base,key,v,receiver] = params;
          assert.equal(base,target,path);
          assert.equal(key,"test262",path);
          assert.equal(v,null,path);
          if (index === 3) {
            assert.equal(typeof receiver,"symbol",path);
            assert.equal(Symbol.keyFor(receiver),undefined,path);
          } else assert.equal(receiver,[0,"",true][index],path);
          assert.equal(ctx[counters[index]],0,path);
          const result = Reflect.apply(f,self,params);
          assert.equal(result,true,path);
          assert.equal(ctx[counters[index]],1,path);
          calls.push(index);
          return result;
        }
      });
      const proxy = Reflect.construct(fn,[target,handler]);
      proxies.push(proxy);
      return proxy;
    }
  });
  return protos => {
    assert.deepEqual(calls,[0,1,2,3],path);
    assert.equal(proxies.length,4,path);
    for (let i=0;i<4;i++) assert.equal(Object.getPrototypeOf(protos[i]),proxies[i],path);
  };
}

function observe(ctx,row,spec,source,secondary) {
  const {path} = row;
  const restored = surroundings(ctx,row,spec,source);
  const probes = literalProbes(ctx,path);
  const clean = noFailure(ctx,path);
  const captured = secondary ? capture(ctx,path) : undefined;
  return result => {
    assert.equal(result,undefined,path);
    const {ctx:target,root,protos} = restored();
    if (spec.kind === "read") {
      for (let i=0;i<4;i++) {
        probes.same(labels[i]);
        assert.equal(Object.getPrototypeOf(protos[i]),root,path);
        expectData(path,protos[i],"test262",labels[i],true,true,true);
      }
      if (spec.profile === other) {
        assert.equal(typeof target.value,"symbol",path);
        expectData(path,target,"value",target.value,true,true,true);
      }
    } else {
      const ids = [];
      for (let i=0;i<4;i++) {
        probes.same(1,i === 0 ? "number" : "string");
        expectData(path,ctx,counters[i],1,true,true,false);
        assert.equal("test262" in protos[i],false,path);
        const spy = Object.getPrototypeOf(protos[i]);
        assert.equal(Object.getPrototypeOf(spy),ctx.Object.prototype,path);
        assert.equal(Reflect.ownKeys(spy).length,0,path);
        ids.push(spy);
      }
      assert.equal(new Set(ids).size,4,path);
      expectData(path,ctx,"spy",ids[3],true,true,false);
      captured?.(protos);
    }
    probes.finish(4);
    clean();
  };
}

function monitor(ctx,row,mode,spec,source) {
  const finish = observe(ctx,row,spec,source,false);
  return result => {
    finish(result);
    if (spec.kind === "write") {
      trace(row,mode,spec,source,t => observe(t,row,spec,source,true));
    }
  };
}

function observer(profile) {
  return makeObserver(new Map([...cases].filter(([,s]) => s.profile === profile)),monitor);
}
export const referencePrimitive = observer(local);
export const referencePrimitiveRealm = observer(other);
