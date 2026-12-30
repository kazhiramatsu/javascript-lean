import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropProxies.js",{"sha256":"ac23349f33e437d14257e73e227fbee07073ba4d5861e17a10b59f471e288b7a","kind":"chain","probes":11,"profile":"smSuperProxyChain","dynamic":true}],
]);

const gate = pinned(cases,new Map([
  ["smSuperProxyChain",{flags:[],modes:["sloppy","strict"]}]
]));

// Check the main Script and its harness, but keep strings disabled there.
// Only an isolated foreign global receives string compilation permission.
export function verifyEval(row,profile,harness) {
  if (profile !== "smSuperProxyChain") return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,profile,harness),true,row.path);
  return true;
}

export const smSuperProxyChain = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  gate.requireSource(row,spec,source);
  const get = Object.getPrototypeOf, desc = Object.getOwnPropertyDescriptor;
  const read = name => new Script(name).runInContext(ctx,{timeout:1000});
  const original = ctx.assert.sameValue, local = ctx.eval;
  const NativeProxy = ctx.Proxy, setProto = ctx.Object.setPrototypeOf;
  const pairs = [], switches = [];
  let foreign, intrinsic, count = 0, visits = 0;
  for (const k of ["$262","g","wrappedSuper","wrappedBase","unwrappedDerived"])
    assert.equal(k in ctx,false,path);
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(this,host,path);
      assert.equal(args.length,0,path);
      assert.equal(++visits,1,path);
      assert.equal(count,9,path);
      const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
      foreign = new Script("globalThis").runInContext(fresh,{timeout:1000});
      intrinsic = foreign.eval;
      for (const key of ["eval","Object","Function","Proxy","TypeError"]) {
        assert.equal(typeof foreign[key],"function",path);
        assert.notEqual(foreign[key],ctx[key],path);
      }
      for (const k of ["$262","assert","midInstance","wrappedBase","unwrappedDerived"])
        assert.equal(k in foreign,false,path);
      return Object.freeze({__proto__:null,global:foreign});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});

  // Preserve real proxy targets, handlers and trap receiver identities.
  // Observing a Proxy by reading through it here could trigger a trap.
  const proxy = new Proxy(NativeProxy,{construct(fn,args,nt) {
    const i = pairs.length;
    assert.equal(nt,proxy,path);
    assert.equal(args.length,2,path);
    assert.equal(count,[0,0,0,8][i],path);
    const [target,handler] = args;
    if (i === 0) {
      assert.equal(target,read("base"),path);
      assert.equal(handler,read("midStaticHandler"),path);
      assert.deepEqual(Reflect.ownKeys(handler),[],path);
    } else if (i <= 2) {
      assert.equal(target,i === 1 ? ctx.Object.prototype : read("mid").prototype,path);
      assert.equal(handler,read(i === 1 ? "baseHandler" : "childHandler"),path);
      assert.deepEqual(Reflect.ownKeys(handler),["get","set"],path);
      assert.equal(handler.get.length,i === 1 ? 3 : 0,path);
      assert.equal(handler.set.length,i === 1 ? 4 : 0,path);
    } else {
      assert.equal(i,3,path);
      assert.deepEqual(Reflect.ownKeys(handler),[],path);
      assert.deepEqual(Reflect.ownKeys(target),["method"],path);
      assert.equal(get(target),ctx.Object.prototype,path);
      assert.equal(typeof target.method,"function",path);
    }
    const result = Reflect.construct(fn,args,nt);
    pairs.push({target,handler,result});
    return result;
  }});
  ctx.Proxy = proxy;
  ctx.Object.setPrototypeOf = new Proxy(setProto,{apply(fn,receiver,args) {
    assert.equal(receiver,ctx.Object,path);
    assert.equal(args.length,2,path);
    const i = switches.length;
    assert.equal(count,[0,0,10][i],path);
    const [object,parent] = args;
    assert.equal(object,i === 2 ? ctx.unwrappedDerived : read(i ? "child" : "base").prototype,path);
    assert.equal(parent,i === 2 ? ctx.wrappedBase : pairs[i+1].result,path);
    assert.equal(get(object),i === 1 ? read("mid").prototype : ctx.Object.prototype,path);
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,object,path);
    assert.equal(get(object),parent,path);
    switches.push(object);
    return out;
  }});
  ctx.assert.sameValue = new Proxy(original,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    const i = count;
    assert.ok(i < spec.probes,path);
    const child = read("child"), instance = read("midInstance");
    const expectation = [instance,"looking",true,instance,"found",true,child,true,true,true,42];
    for (const value of args) assert.equal(value,expectation[i],path);
    assert.equal(read("setterCalled"),i < 2 ? undefined : true,path);
    assert.equal(read("getterCalled"),i < 4 ? undefined : true,path);
    assert.equal(get(read("mid")),pairs[0].result,path);
    assert.equal(get(instance),read("mid").prototype,path);
    assert.equal(pairs[0].handler.get,i < 6 ? undefined : ctx.midGet,path);
    assert.equal(switches.length,i === 10 ? 3 : 2,path);
    if (i < 6) assert.equal(Object.hasOwn(child,"called"),false,path);
    else assert.equal(desc(child,"called").value,i > 6,path);
    assert.equal(visits,i < 9 ? 0 : 1,path);
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    count++;
    return out;
  }});
  return result => {
    ctx.Proxy = NativeProxy;
    ctx.Object.setPrototypeOf = setProto;
    ctx.assert.sameValue = original;
    assert.equal(result,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(visits,1,path);
    assert.equal(pairs.length,4,path);
    assert.equal(switches.length,3,path);
    assert.equal(ctx.eval,local,path);
    assert.equal(ctx.g,foreign,path);
    assert.equal(foreign.eval,intrinsic,path);
    assert.equal(get(read("base").prototype),pairs[1].result,path);
    assert.equal(get(read("child").prototype),pairs[2].result,path);
    assert.deepEqual(Reflect.ownKeys(read("midInstance")),[],path);
    for (const object of [ctx.wrappedBase,ctx.wrappedSuper]) {
      assert.equal(get(object),foreign.Object.prototype,path);
      assert.equal(get(object.method),foreign.Function.prototype,path);
      assert.deepEqual(Reflect.ownKeys(object),["method"],path);
    }
    assert.notEqual(ctx.wrappedBase,ctx.wrappedSuper,path);
    assert.equal(get(ctx.unwrappedDerived),ctx.wrappedBase,path);
    assert.equal(get(ctx.unwrappedDerived.method),ctx.Function.prototype,path);
    assert.equal(desc(ctx.unwrappedDerived,"__secretProp__").value,42,path);
    assert.equal("__secretProp__" in ctx.wrappedBase,false,path);
  };
});
