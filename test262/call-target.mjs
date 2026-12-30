import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/new.target/value-via-call.js",{"sha256":"b4cc27c2f76f814b825c2bc572d6a337ec8168597120670b615eb82270ae0e2a","kind":"direct","probes":1,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-fpapply.js",{"sha256":"7da718539eaedb7e87e10450fd3b60fabaa14b44938926afd531a4bbc35df8ab","kind":"apply","probes":1,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-fpcall.js",{"sha256":"6d59bf08bad987a7c74999996a57a740ba26701e34edf81ff633c56869bd6810","kind":"call","probes":1,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-member.js",{"sha256":"f18e2268cc4aaee1426db88d2ceff3af72ca50925be057410f58fe3776696a3b","kind":"member","probes":1,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-new.js",{"sha256":"2736e29450eb3ce303b7343c97539cca26842a29e92a8f59509fbcf624113736","kind":"new","probes":2,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-reflect-apply.js",{"sha256":"1c45ce50e6352677dda6ac813de9e9a9a323b27b133afba91f095388217e385f","kind":"reflectApply","probes":1,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-reflect-construct.js",{"sha256":"7b45ad7277e1816ecd5efaf1fe8ebd44173ea8718c26d6a596d7d8942b40dac4","kind":"construct","probes":2,"profile":"callTarget"}],
  ["test/language/expressions/new.target/value-via-tagged-template.js",{"sha256":"28cf9e98ceac4d5d06c9c6fc43984936e8760f4fe1cb296544c3d52be5d0cf11","kind":"tag","probes":1,"profile":"callTarget"}],
]);


const messages = {
  new: ["Invoked without Arguments","Invoked with Arguments"],
  construct: ["NewTarget unspecified","NewTarget explicitly defined"]
};

function monitor(ctx,{path},_mode,{kind,probes}) {
  const names = ["newTarget","obj","customNewTarget","f"];
  const fresh = new Set(Reflect.ownKeys(ctx));
  for (const k of names) assert.equal(k in ctx,false,path);
  const proto = ctx.Object.prototype;
  const fnProto = ctx.Function.prototype;
  const arrayProto = ctx.Array.prototype;
  const noError = noFailure(ctx,path);
  const messagesHere = messages[kind];
  const made = [];
  let count = 0;
  let forwarded = 0;
  function verifyArray(xs) {
    assert.equal(Array.isArray(xs),true,path);
    assert.equal(Object.getPrototypeOf(xs),arrayProto,path);
    assert.equal(xs.length,0,path);
  }
  if (kind === "construct") {
    ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
      apply(fn,receiver,args) {
        assert.equal(receiver,ctx.Reflect,path);
        assert.equal(forwarded,count,path);
        assert.equal(args.length,2+count,path);
        assert.equal(args[0],ctx.f,path);
        verifyArray(args[1]);
        if (count) assert.equal(args[2],ctx.customNewTarget,path);
        const target = count ? ctx.customNewTarget : ctx.f;
        assert.equal(ctx.newTarget,count ? ctx.f : null,path);
        const out = Reflect.apply(fn,receiver,args);
        assert.equal(Object.getPrototypeOf(out),target.prototype,path);
        assert.equal(ctx.newTarget,target,path);
        assert.equal(made.includes(out),false,path);
        made.push(out);
        forwarded++;
        return out;
      }
    });
  }
  if (kind === "reflectApply") {
    ctx.Reflect.apply = new Proxy(ctx.Reflect.apply,{
      apply(fn,receiver,args) {
        if (args[0] !== ctx.f || typeof ctx.f !== "function") return Reflect.apply(fn,receiver,args);
        assert.equal(receiver,ctx.Reflect,path);
        assert.equal(args.length,3,path);
        assert.equal(Object.getPrototypeOf(args[1]),proto,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),[],path);
        verifyArray(args[2]);
        assert.equal(ctx.newTarget,null,path);
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.equal(ctx.newTarget,undefined,path);
        forwarded++;
        return result;
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(count < probes,path);
      const expected = kind === "construct" && count === 1 ? ctx.customNewTarget :
        messagesHere ? ctx.f : undefined;
      assert.equal(args.length,messagesHere ? 3 : 2,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(ctx.newTarget,expected,path);
      if (messagesHere) assert.equal(args[2],messagesHere[count],path);
      count++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    noError();
    assert.equal(count,probes,path);
    assert.equal(forwarded,kind === "construct" ? 2 : kind === "reflectApply" ? 1 : 0,path);
    const expected = new Map([["newTarget",kind === "construct" ? ctx.customNewTarget :
      kind === "new" ? ctx.f : undefined]]);
    function ordinary(name) {
      const f = ctx[name];
      assert.equal(Object.getPrototypeOf(f),fnProto,path);
      assert.equal(f.name,name,path);
      assert.equal(f.length,0,path);
      assert.equal(f.prototype.constructor,f,path);
      expected.set(name,f);
    }
    if (kind === "member") {
      const d = Object.getOwnPropertyDescriptor(ctx.obj,"m");
      assert.deepEqual(d,{get:d.get,set:undefined,enumerable:true,configurable:true},path);
      assert.equal(Object.getPrototypeOf(ctx.obj),proto,path);
      assert.equal(Object.getPrototypeOf(d.get),fnProto,path);
      assert.equal(d.get.name,"get m",path);
      assert.equal(d.get.length,0,path);
      assert.equal(Object.hasOwn(d.get,"prototype"),false,path);
      expected.set("obj",ctx.obj);
    } else {
      ordinary("f");
      if (kind === "construct") {
        ordinary("customNewTarget");
        assert.notEqual(ctx.customNewTarget,ctx.f,path);
        assert.notEqual(ctx.customNewTarget.prototype,ctx.f.prototype,path);
      }
    }
    assert.equal(Reflect.ownKeys(ctx).filter(k=>!fresh.has(k)).length,expected.size,path);
    bindings(ctx,path,names,expected);
  };
}

export const callTarget = makeObserver(cases,monitor);
