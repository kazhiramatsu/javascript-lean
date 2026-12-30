import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const local = "functionProxyThrow";
const cross = "functionProxyThrowRealm";
const cases = new Map([
  ["test/built-ins/Function/internals/Construct/base-ctor-revoked-proxy-realm.js", {sha256:"eec6526e0031945eea04ac42e12d88e516b53707703c5b8c40213453223e9238",profile:cross,probes:2,dynamic:false}],
  ["test/built-ins/Function/internals/Construct/base-ctor-revoked-proxy.js", {sha256:"fdbdbe0de7fdfb198236c70bedf917e1ba6c33d49813cd3dcc4bd2d163319fed",profile:local,probes:2,dynamic:false}]
]);
const gate = pinned(cases, new Map([
  [local,{flags:[],modes:["sloppy","strict"]}],
  [cross,{flags:[],modes:["sloppy","strict"]}]
]));

// Register in preflight only. Main Scripts never need string compilation.
export function preflight(row,profile,harness) {
  if (profile !== local && profile !== cross) return false;
  assert.deepEqual(row.features,profile === local ? ["Proxy"] : ["cross-realm","Proxy"],row.path);
  assert.equal(gate.verifyEval(row,profile,harness),false,row.path);
  return true;
}

const observeProfile = profile => makeObserver(
  new Map([...cases].filter(([,spec])=>spec.profile === profile)),(ctx,row,mode,spec,source) => {
  const { path } = row;
  gate.requireSource(row,spec,source);
  const label = path + " [" + mode + "]";
  const remote = profile === cross;
  const check = ctx.assert.sameValue;
  const throws = ctx.assert.throws;
  const trace = [];
  let home, revocable, revoke, get, handle, trapOwner, target, error;
  for (const id of ["$262","other","handle","handlers","f"]) assert.equal(id in ctx,false,label);
  function watch(global) {
    assert.equal(home,undefined,label);
    home = global;
    revocable = home.Proxy.revocable;
    home.Proxy.revocable = new Proxy(revocable,{
      apply(fn,self,args) {
        trace.push("factory");
        assert.equal(self,home.Proxy,label);
        assert.equal(handle,undefined,label);
        assert.equal(args.length,2,label);
        [target,trapOwner] = args;
        assert.equal(Object.getPrototypeOf(target),ctx.Function.prototype,label);
        assert.equal(Object.getPrototypeOf(trapOwner),ctx.Object.prototype,label);
        assert.equal(trapOwner,ctx.handlers,label);
        assert.equal("construct" in trapOwner,false,label);
        const d = Object.getOwnPropertyDescriptor(target,"prototype");
        assert.equal(d.writable,true,label);
        assert.equal(d.configurable,false,label);
        get = trapOwner.get;
        trapOwner.get = new Proxy(get,{
          apply(trap,owner,params) {
            trace.push("get");
            assert.equal(owner,trapOwner,label);
            assert.equal(params.length,3,label);
            assert.equal(params[0],target,label);
            assert.equal(params[1],"prototype",label);
            assert.equal(params[2],handle.proxy,label);
            const output = Reflect.apply(trap,owner,params);
            trace.push("return");
            assert.equal(output,undefined,label);
            return output;
          }
        });
        handle = Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(handle),home.Object.prototype,label);
        revoke = handle.revoke;
        assert.equal(Object.getPrototypeOf(revoke),home.Function.prototype,label);
        handle.revoke = new Proxy(revoke,{
          apply(method,record,params) {
            trace.push("revoke");
            assert.equal(record,handle,label);
            assert.equal(params.length,0,label);
            const result = Reflect.apply(method,record,params);
            assert.equal(result,undefined,label);
            return result;
          }
        });
        return handle;
      }
    });
  }
  if (remote) {
    const host = Object.freeze({
      __proto__:null,
      createRealm(...args) {
        assert.equal(this,host,label);
        assert.equal(args.length,0,label);
        const fresh = scriptContext({codeGeneration:{strings:false,wasm:false}});
        const global = new Script("globalThis").runInContext(fresh,{timeout:1000});
        for (const k of ["TypeError","Object","Function","Proxy"]) assert.notEqual(global[k],ctx[k],label);
        watch(global);
        return Object.freeze({__proto__:null,global});
      }
    });
    Object.setPrototypeOf(host.createRealm,null);
    Object.freeze(host.createRealm);
    Object.defineProperty(ctx,"$262",{value:host});
  } else watch(ctx);
  ctx.assert.sameValue = new Proxy(check,{apply(fn,self,args) {
    trace.push("typeof");
    assert.equal(self,ctx.assert,label);
    assert.equal(args.length,2,label);
    assert.equal(args[0],"function",label);
    assert.equal(args[1],"function",label);
    assert.equal(ctx.f,handle.proxy,label);
    return Reflect.apply(fn,self,args);
  }});
  ctx.assert.throws = new Proxy(throws,{apply(fn,self,args) {
    trace.push("assert");
    assert.equal(self,ctx.assert,label);
    assert.equal(args.length,2,label);
    assert.equal(args[0],ctx.TypeError,label);
    const probe = new Proxy(args[1],{apply(exercise,receiver,params) {
      trace.push("construct");
      assert.equal(params.length,0,label);
      try {
        return Reflect.apply(exercise,receiver,params);
      } catch (e) {
        error = e;
        trace.push("caught");
        throw e;
      }
    }});
    return Reflect.apply(fn,self,[ctx.TypeError,probe]);
  }});
  return result => {
    ctx.assert.sameValue = check;
    ctx.assert.throws = throws;
    home.Proxy.revocable = revocable;
    trapOwner.get = get;
    handle.revoke = revoke;
    assert.equal(result,undefined,label);
    assert.deepEqual(trace,["factory","typeof","assert","construct","get","revoke","return","caught"],label);
    assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,label);
    assert.equal(error.constructor,ctx.TypeError,label);
    if (remote) assert.notEqual(error.constructor,home.TypeError,label);
    assert.equal(typeof ctx.f,"function",label);
    // A separate Reflect operation confirms that the proxy stayed revoked.
    assert.throws(()=>ctx.Reflect.getPrototypeOf(ctx.f),
      e => Object.getPrototypeOf(e) === ctx.TypeError.prototype,label);
  };
});

export const functionProxyThrow = observeProfile(local);
export const functionProxyThrowRealm = observeProfile(cross);
