import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/built-ins/Error/isError/bigints.js",{"sha256":"7a45201fc14d3c5b559cd1b9d21bae0453a943a8992770da8e312c6a8373b6af","kind":"bigint","probes":4,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/error-subclass.js",{"sha256":"a0c061bf0db346353dd03456a4f7dd895757f0833bdd229b9c4ab8ca1a0566a2","kind":"derived","probes":9,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/errors-other-realm.js",{"sha256":"aff0cbcf2765f47157cc9a78b7e540927f57f4f4aa5394e620ef4c7bb61f9f83","kind":"other","probes":9,"profile":"errorIdentityCross"}],
  ["test/built-ins/Error/isError/errors.js",{"sha256":"b549e343b13a75f6536f825780b8ed873708c4ab8c7c1eb40a1d72133b75a1dd","kind":"errors","probes":9,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/fake-errors.js",{"sha256":"fc80589ceeae92017f88414450088ac8c35df94805c53fe1374fa15b288af317","kind":"spoof","probes":1,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/is-a-constructor.js",{"sha256":"2250f61b6da44d6d4842d5eb6bff90b4fdcda666d2955d0af5f85fdb2c0ef783","kind":"constructor","probes":2,"profile":"errorIdentityConstructor"}],
  ["test/built-ins/Error/isError/name.js",{"sha256":"98e114f9686ac5129db7a77d1885f19cdd162ead83ea79633d7b1a64a1e15c98","kind":"name","probes":1,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/non-error-objects-other-realm.js",{"sha256":"3cd2d907491ebdec8e6dc02671cd71830cdb9a08b82b35f1d4bb0aeb7fe45b32","kind":"dynamic","probes":13,"profile":"errorIdentityDynamic"}],
  ["test/built-ins/Error/isError/non-error-objects.js",{"sha256":"127258bf41e20bdb9ee79c86af7f8210a156dd66992fd4cc22067181f3a0a6fe","kind":"objects","probes":13,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/primitives.js",{"sha256":"447a2f1ef38241bde9ac6f23b54db6b76cd31112f9eb9f9baadab0232b68225b","kind":"primitive","probes":13,"profile":"errorIdentity"}],
  ["test/built-ins/Error/isError/symbols.js",{"sha256":"3ecd5d5ebb415b97c0655389db7e825577f195cfc94b217dcb921c85ef988f12","kind":"symbol","probes":1,"profile":"errorIdentity"}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const core = pinned(cases,new Map([
  ["errorIdentity",mode],["errorIdentityCross",mode],["errorIdentityDynamic",mode]
]));
const ctor = pinned(cases,new Map([
  ["errorIdentityConstructor",{...mode,includes:["isConstructor.js"]}]
]),new Map([...scripts,["isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32"]]));

const gate = profile => profile === "errorIdentityConstructor" ? ctor : core;
export function verifyEval(row,profile,harness) {
  // No main Script realm receives string compilation.
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}

const families = ["Error","EvalError","RangeError","ReferenceError","SyntaxError","TypeError",
  "URIError","AggregateError","SuppressedError"];
const positive = k => k === "derived" || k === "errors" || k === "other";
const foreign = k => k === "dynamic" || k === "other";

function install(ctx,row,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  let other;
  if (foreign(spec.kind)) {
    assert.equal(Object.hasOwn(ctx,"$262"),false,path);
    Object.defineProperty(ctx,"$262",{value:Object.freeze({
      createRealm() {
        assert.equal(other,undefined,path);
        // Only the pinned file containing new other.Function("") is granted
        // a single disposable realm with strings enabled and no host hooks.
        const strings = spec.profile === "errorIdentityDynamic" &&
          path === "test/built-ins/Error/isError/non-error-objects-other-realm.js";
        assert.equal(strings,spec.kind === "dynamic",path);
        other = scriptContext({codeGeneration:{strings,wasm:false}});
        assert.equal(Object.hasOwn(other,"$262"),false,path);
        for (const name of [...families,"Object","Array","Function","RegExp"]) {
          assert.equal(typeof other[name],"function",path);
          assert.notEqual(other[name],ctx[name],path);
          assert.notEqual(other[name].prototype,ctx[name].prototype,path);
        }
        return Object.freeze({global:other});
      }
    })});
  }
  return {
    realm() {
      if (!foreign(spec.kind)) return ctx;
      assert.ok(other,path);
      assert.equal(ctx.other,other,path);
      return other;
    }
  };
}

function receiver(ctx,home,path,kind,args,index) {
  const [x] = args;
  assert.equal(args.length,kind === "primitive" && index === 0 ? 0 : 1,path);
  if (positive(kind)) {
    const name = families[index];
    const base = home[name];
    const proto = Object.getPrototypeOf(x);
    if (kind === "derived") {
      assert.notEqual(proto,base.prototype,path);
      assert.equal(Object.getPrototypeOf(proto),base.prototype,path);
      assert.equal(Object.getPrototypeOf(proto.constructor),base,path);
      assert.equal(proto.constructor.name,"My"+name,path);
    } else assert.equal(proto,base.prototype,path);
    if (kind === "other") assert.equal(x instanceof ctx.Error,false,path);
    if (name === "AggregateError") {
      assert.equal(Object.getPrototypeOf(x.errors),home.Array.prototype,path);
      assert.equal(x.errors.length,0,path);
    }
    if (name === "SuppressedError") {
      for (const key of ["error","suppressed"]) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(x,key),
          { value:undefined, writable:true, enumerable:false, configurable:true },path);
      }
    }
  } else if (kind === "spoof") {
    assert.equal(x,ctx.fakeError,path);
    assert.equal(x.constructor,ctx.Error,path);
    assert.equal(Object.getPrototypeOf(x),ctx.Error.prototype,path);
    assert.equal(Object.hasOwn(x,"stack"),true,path);
    assert.equal(Object.hasOwn(Object.getOwnPropertyDescriptor(x,"stack"),"value"),true,path);
    assert.equal(x[Symbol.toStringTag],"Error",path);
    assert.equal(Reflect.apply(ctx.Object.prototype.toString,x,[]),"[object Error]",path);
  } else if (kind === "objects" || kind === "dynamic") {
    if (index >= 4) return assert.equal(x,home[families[index-4]],path);
    const name = ["Object","Array","Function","RegExp"][index];
    assert.equal(Object.getPrototypeOf(x),home[name].prototype,path);
    if (index === 2 && kind === "dynamic") {
      assert.equal(x.name,"anonymous",path);
      assert.equal(x.length,0,path);
    }
    if (index === 3) {
      assert.equal(x.global,kind === "objects",path);
      assert.equal(x.lastIndex,0,path);
    }
  } else if (kind === "symbol") {
    assert.equal(typeof x,"symbol",path);
    assert.equal(x.description,undefined,path);
  } else if (kind === "bigint") {
    assert.equal(x,[0n,42n,0n,42n][index],path);
  } else {
    assert.equal(kind,"primitive",path);
    assert.equal(x,[undefined,undefined,null,true,false,0,-0,NaN,Infinity,-Infinity,42,"","foo"][index],path);
  }
}

function observeCalls(row,mode,spec,source) {
  const {path} = row;
  gate(spec.profile).trace(row,mode,spec,source,ctx => {
    const env = install(ctx,row,spec,source);
    const identities = new Set();
    let calls = 0;
    ctx.Error.isError = new Proxy(ctx.Error.isError,{
      apply(fn,self,args) {
        assert.equal(self,ctx.Error,path);
        const i = calls++;
        assert.ok(i < spec.probes,path);
        receiver(ctx,env.realm(),path,spec.kind,args,i);
        if (positive(spec.kind)) {
          assert.ok(!identities.has(args[0]),path);
          identities.add(args[0]);
        }
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,positive(spec.kind),path);
        return result;
      }
    });
    return out => {
      assert.equal(out,undefined,path);
      assert.equal(calls,spec.probes,path);
      env.realm();
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  const env = install(ctx,row,spec,source);
  const {path} = row;
  const finish = noFailure(ctx,path);
  const method = ctx.Error.isError;
  assert.equal(typeof method,"function",path);
  assert.equal(method.name,"isError",path);
  assert.equal(method.length,1,path);
  assert.equal(Object.hasOwn(method,"prototype"),false,path);
  let same = 0, thrown = 0, helpers = 0;
  if (spec.kind === "constructor") {
    ctx.isConstructor = new Proxy(ctx.isConstructor,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],method,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,false,path);
        helpers++;
        return result;
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const value = spec.kind === "name" ? "isError" : positive(spec.kind);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args.length,spec.kind === "constructor" ? 3 : 2,path);
      same++;
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],ctx.TypeError,path);
      const result = Reflect.apply(fn,self,args);
      thrown++;
      return result;
    }
  });
  return out => {
    assert.equal(out,undefined,path);
    finish();
    env.realm();
    assert.equal(ctx.Error.isError,method,path);
    assert.equal(same+thrown,spec.probes,path);
    assert.equal(thrown,spec.kind === "constructor" ? 1 : 0,path);
    assert.equal(helpers,thrown,path);
    if (spec.kind !== "constructor" && spec.kind !== "name") observeCalls(row,mode,spec,source);
  };
}

export const errorIdentity = makeObserver(select(cases,"errorIdentity"),monitor);
export const errorIdentityCross = makeObserver(select(cases,"errorIdentityCross"),monitor);
export const errorIdentityConstructor = makeObserver(select(cases,"errorIdentityConstructor"),monitor);
export const errorIdentityDynamic = makeObserver(select(cases,"errorIdentityDynamic"),monitor);
