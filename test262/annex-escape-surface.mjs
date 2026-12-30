import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/built-ins/escape/not-a-constructor.js",{"sha256":"4c5e31e93d7e420d9b0addf72dd41415aba132fd33dfc5378b8d3802802f3706","kind":"escape","probes":2,"profile":"annexEscapeSurface"}],
  ["test/annexB/built-ins/escape/prop-desc.js",{"sha256":"0cf18693326b2ca65370b8ba2880959cd18bfa8b5a47a599d8dfa98da0be3eaa","kind":"escape","probes":3,"profile":"annexEscapeSurfaceProperty"}],
  ["test/annexB/built-ins/unescape/not-a-constructor.js",{"sha256":"c4c9f7e100665d4e1ca7c2d7c50410a34dcec837b21310457566f94f2ce117cc","kind":"unescape","probes":2,"profile":"annexEscapeSurface"}],
  ["test/annexB/built-ins/unescape/prop-desc.js",{"sha256":"4ff5aa6a2ced4f89422d76cce2391b1442d3562b439986e720e8496a8fc6da2b","kind":"unescape","probes":3,"profile":"annexEscapeSurfaceProperty"}],
]);

function monitor(ctx,{path},mode,spec) {
  const name = spec.kind;
  const property = spec.profile === "annexEscapeSurfaceProperty";
  const global = new Script("globalThis").runInContext(ctx,{timeout:1000});
  const native = global[name];
  const descriptor = Object.getOwnPropertyDescriptor(global,name);
  assert.equal(typeof native,"function",path);
  assert.equal(native.name,name,path);
  assert.equal(native.length,1,path);
  assert.equal(descriptor.value,native,path);
  assert.equal(descriptor.writable,true,path);
  assert.equal(descriptor.enumerable,false,path);
  assert.equal(descriptor.configurable,true,path);
  assert.equal("prototype" in native,false,path);
  const events = [];
  let inside = false;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (!inside) {
        assert.equal(args.length,property ? 2 : 3,path);
        assert.equal(args[0],property ? "function" : false,path);
        assert.equal(args[1],args[0],path);
        events.push("same");
      }
      return Reflect.apply(fn,self,args);
    }
  });
  if (property) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[0],global,path);
        assert.equal(args[1],name,path);
        assert.deepEqual(Object.keys(args[2]),["writable","enumerable","configurable"],path);
        for (const attr of Object.keys(args[2])) assert.equal(args[2][attr],descriptor[attr],path);
        events.push("probe");
        inside = true;
        try {
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,true,path);
          assert.equal(Object.hasOwn(global,name),false,path);
          return result;
        } finally { inside = false; }
      }
    });
  } else {
    ctx.isConstructor = new Proxy(ctx.isConstructor,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],native,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,false,path);
        events.push("helper");
        return result;
      }
    });
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.TypeError,path);
        const callback = new Proxy(args[1],{
          apply(test,receiver,xs) {
            try { return Reflect.apply(test,receiver,xs); }
            catch (error) {
              assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
              events.push("TypeError");
              throw error;
            }
          }
        });
        const result = Reflect.apply(fn,self,[args[0],callback]);
        events.push("caught");
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,property ? true : undefined,path);
    assert.equal(Object.hasOwn(global,name),!property,path);
    assert.deepEqual(events,property ? ["same","same","probe"] :
      ["helper","same","TypeError","caught"],path);
  };
}

export const annexEscapeSurface = makeObserver(select(cases,"annexEscapeSurface"),monitor);
export const annexEscapeSurfaceProperty = makeObserver(select(cases,"annexEscapeSurfaceProperty"),monitor);
