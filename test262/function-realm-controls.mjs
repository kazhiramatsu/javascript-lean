// The caller and the inactive constructor may both have a ReferenceError
// named "ReferenceError". Compare identities before looking at any message.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const incomplete = new Set(["bare_return","empty_body","void_return"]);
const uninitialized = new Set([...incomplete,"unbound_result"]);

export function constructorControl(ctx,id,source,valid,run) {
  const [group,test] = id.split(".");
  const cls = group === "FunctionClassThrow";
  assert.ok(cls || group === "FunctionProxyThrow",id);
  const remote = source.includes("$262.createRealm()");
  const expectedForeign = cls && uninitialized.has(test);
  let created = 0, calls = 0, inner, raised;
  if (remote) {
    const host = Object.freeze({createRealm() {
      assert.equal(++created,1,id);
      inner = scriptContext({codeGeneration:{strings:cls,wasm:false}});
      for (const name of ["TypeError","ReferenceError","Function"]) assert.notEqual(ctx[name],inner[name],id);
      return Object.freeze({global:inner});
    }});
    Object.defineProperty(ctx,"$262",{value:host});
  }
  if (expectedForeign) {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
      assert.equal(++calls,1,id);
      assert.equal(args[0],valid==="true" ? ctx.ReferenceError : ctx.TypeError,id);
      args[1] = new Proxy(args[1],{apply(callback,receiver,argv) {
        try { return Reflect.apply(callback,receiver,argv); }
        catch (err) { raised=err; throw err; }
      }});
      return Reflect.apply(fn,self,args);
    }});
  }
  if (!expectedForeign && valid==="true") assert.doesNotThrow(run,id);
  else {
    assert.throws(run,err => err?.constructor===ctx.Test262Error && err instanceof ctx.Test262Error,id);
    if (expectedForeign) {
      assert.equal(calls,1,id);
      assert.equal(raised.constructor,inner.ReferenceError,id);
      assert.equal(Object.getPrototypeOf(raised),inner.ReferenceError.prototype,id);
      assert.notEqual(raised.constructor,ctx.ReferenceError,id);
      assert.equal(incomplete.has(test),valid==="true",id);
    }
  }
  assert.equal(created,Number(remote),id);
}

export function constructorSample() {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  const foreign=scriptContext({codeGeneration:{strings:false,wasm:false}});
  return ["","return;","return void 0;","return 1;","return null;"].map(body=>{
    ctx.C = new Script("(class extends Object {constructor(){"+body+"}})").runInContext(foreign,{timeout:1000});
    const [name,caller] = new Script("try { new C(); } catch(e) { [e.name,e.constructor===globalThis[e.name]]; }")
      .runInContext(ctx,{timeout:1000});
    assert.equal(name,body==="return 1;"||body==="return null;"?"TypeError":"ReferenceError");
    const error = new Script("try { new C(); } catch(e) { e; }").runInContext(ctx,{timeout:1000});
    assert.equal(error.constructor,(caller?ctx:foreign)[name]);
    return {body,name,origin:caller?"caller":"callee"};
  });
}
