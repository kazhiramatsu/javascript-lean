import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/proxytrapshelper-default.js",{"sha256":"fe241b4ad2f7abcb77ddfbfb2deb5219ee8a09c733ab7f3881ed0b804492c11d","kind":"default","probes":14,"profile":"harnessProxy"}],
  ["test/harness/proxytrapshelper-overrides.js",{"sha256":"0c1a0ff3c250c9cb0672b662ac05b03c98f1f85d002ede6de3fe6019c47f6a66","kind":"overrides","probes":14,"profile":"harnessProxy"}],
]);

const slots = new Map([
  ["getPrototypeOf","[[GetPrototypeOf]] trap called"],
  ["setPrototypeOf","[[SetPrototypeOf]] trap called"],
  ["isExtensible","[[IsExtensible]] trap called"],
  ["preventExtensions","[[PreventExtensions]] trap called"],
  ["getOwnPropertyDescriptor","[[GetOwnProperty]] trap called"],
  ["has","[[HasProperty]] trap called"],
  ["get","[[Get]] trap called"],
  ["set","[[Set]] trap called"],
  ["deleteProperty","[[Delete]] trap called"],
  ["defineProperty","[[DefineOwnProperty]] trap called"],
  ["enumerate","[[Enumerate]] trap called: this trap has been removed"],
  ["ownKeys","[[OwnPropertyKeys]] trap called"],
  ["apply","[[Call]] trap called"],
  ["construct","[[Construct]] trap called"],
]);

export function requireProxyHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("proxyTrapsHelper.js")),
    "0fb687804ab799e320c5dc4a0d4316162e6a14c286873405d881a151cb15787a");
}

function prepare(ctx,{path},_mode,{kind,probes}) {
  assert.equal(typeof ctx.allowProxyTraps,"function",path);
  assert.equal("overrides" in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(Object.getPrototypeOf(ctx.traps),ctx.Object.prototype,path);
    assert.deepEqual(Object.keys(ctx.traps),[...slots.keys()],path);
    assert.equal(new Set(Object.values(ctx.traps)).size,probes,path);
    assert.equal("overrides" in ctx,kind === "overrides",path);
    if (kind === "overrides") {
      assert.deepEqual(Object.keys(ctx.overrides),[...slots.keys()],path);
      assert.equal(new Set(Object.values(ctx.overrides)).size,probes,path);
    }
    for (const name of slots.keys()) {
      assert.equal(typeof ctx.traps[name],"function",path);
      if (kind === "overrides") assert.equal(ctx.overrides[name] === ctx.traps[name],
        name !== "enumerate",path);
    }
  };
}
export const harnessProxy = makeObserver(cases,prepare);

// Interpose on overrides before installation so strict function identity is preserved.
export function traceHarnessProxy(ctx,script,path) {
  const spec = cases.get(path);
  const custom = spec.kind === "overrides";
  const finish = prepare(ctx,{path},null,spec);
  const events = [];
  const restore = [];
  let used = false, handler;
  function replace(obj,name,newValue) {
    const old = Object.getOwnPropertyDescriptor(obj,name);
    Object.defineProperty(obj,name,{...old,value:newValue});
    restore.push(() => Object.defineProperty(obj,name,old));
  }
  function watch(key,fn) {
    return new Proxy(fn,{apply(target,self,args) {
      const event = {key,self,count:args.length,threw:false};
      events.push(event);
      try {
        event.result = Reflect.apply(target,self,args);
        return event.result;
      } catch(error) {
        event.threw = true;
        event.error = error;
        throw error;
      }
    }});
  }
  try {
    replace(ctx,"allowProxyTraps",new Proxy(ctx.allowProxyTraps,{
      apply(fn,self,args) {
        assert.equal(used,false,path);
        used = true;
        assert.equal(args.length,custom ? 1 : 0,path);
        if (custom) {
          assert.equal(args[0],ctx.overrides,path);
          for (const name of slots.keys()) replace(args[0],name,watch(name,args[0][name]));
        }
        handler = Reflect.apply(fn,self,args);
        for (const name of slots.keys()) {
          if (!custom || name === "enumerate") {
            if (custom) assert.notEqual(handler[name],args[0][name],path);
            replace(handler,name,watch(name,handler[name]));
          } else {
            assert.equal(handler[name],args[0][name],path);
          }
        }
        return handler;
      }
    }));
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.ok(used,path);
    assert.equal(handler,ctx.traps,path);
    const names = [...slots.keys()];
    const order = custom ? [...names.filter(key => key !== "enumerate"),"enumerate"] : names;
    assert.deepEqual(events.map(e => e.key),order,path);
    const errors = new Set();
    for (const event of events) {
      assert.equal(event.self,handler,path);
      assert.equal(event.count,0,path);
      assert.equal(event.threw,!custom || event.key === "enumerate",path);
      if (!event.threw) {
        assert.equal(event.result,undefined,path);
      } else {
        assert.equal(Object.getPrototypeOf(event.error),ctx.Test262Error.prototype,path);
        assert.equal(event.error.message,slots.get(event.key),path);
        assert.ok(!errors.has(event.error),path);
        errors.add(event.error);
      }
    }
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
