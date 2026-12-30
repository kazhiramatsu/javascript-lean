import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const path = "test/staging/sm/RegExp/prototype-different-global.js";
const digest = "c27d514620cebc1a2e35b989f39b984d31ea4bde880459afd40e67d14abe554c";
const names = ["global","ignoreCase","multiline","sticky","unicode","source","flags"];

export function foreignRegExpHost(ctx,row,source,trace=false) {
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.equal(sha256(source),digest,path);
  const proto = ctx.RegExp.prototype;
  let foreign, guest, reads = 0, calls = 0, checks = 0, rendered = false;
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(args.length,0,path);
      assert.equal(guest,undefined,path);
      guest = scriptContext({codeGeneration:{strings:false,wasm:false}});
      foreign = guest.RegExp.prototype;
      assert.notEqual(foreign,proto,path);
      assert.notEqual(guest.TypeError,ctx.TypeError,path);
      assert.ok(!("$262" in guest),path);
      return Object.freeze({__proto__:null,global:guest});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  if (!trace) return () => assert.ok(guest,path);

  // Observe the actual local getter calls. Leave the guest's accessors
  // untouched for the generic flags getter and RegExp.prototype.toString.
  const object = ctx.Object;
  object.getOwnPropertyDescriptor = new Proxy(object.getOwnPropertyDescriptor,{
    apply(fn,self,args) {
      assert.equal(self,object,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],proto,path);
      assert.equal(args[1],names[reads],path);
      assert.equal(calls,reads,path);
      assert.equal(checks,2*reads,path);
      const index = reads++, descriptor = Reflect.apply(fn,self,args);
      assert.equal(typeof descriptor.get,"function",path);
      descriptor.get = new Proxy(descriptor.get,{apply(get,receiver,argv) {
        assert.equal(calls++,index,path);
        assert.equal(receiver,foreign,path);
        assert.equal(argv.length,0,path);
        if (index===6) {
          const flags = Reflect.apply(get,receiver,argv);
          assert.equal(flags,"",path);
          return flags;
        }
        assert.equal(checks,2*index+1,path);
        try { Reflect.apply(get,receiver,argv); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          assert.ok(!(error instanceof guest.TypeError),path);
          throw error;
        }
        assert.fail(path);
      }});
      return descriptor;
    }
  });
  proto.toString = new Proxy(proto.toString,{apply(fn,self,args) {
    assert.equal(checks,13,path);
    assert.equal(self,foreign,path);
    assert.equal(args.length,0,path);
    assert.ok(!rendered,path);
    rendered = true;
    return Reflect.apply(fn,self,args);
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    const wanted = checks<12 ? (checks%2===0 ? "function" : true) : checks===12 ? "" : "/(?:)/";
    assert.deepEqual(Array.from(args),[wanted,wanted],path);
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  return () => assert.deepEqual([reads,calls,checks,rendered],[7,7,14,true],path);
}
