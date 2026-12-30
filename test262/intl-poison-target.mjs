import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const plans = new Map([
  ["test/intl402/DisplayNames/ctor-custom-get-prototype-poison-throws.js",
    ["DisplayNames","fecfb3cd463d5b267dc8c5e05f077d2addb009d417db420e97febe778e8ae395"]],
  ["test/intl402/Segmenter/ctor-custom-get-prototype-poison-throws.js",
    ["Segmenter","3bb110bc557a17611b617124dc1b0b8a80f7258faa1b99fafecfbcc7be9cd970"]],
]);

export function intlPoisonTargetMetadata(row,profile) {
  assert.equal(profile,"intlPoisonTarget",row.path);
  const [service,digest] = plans.get(row.path) ?? [];
  assert.ok(service,row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Intl." + service,"Reflect","Proxy"],
      [],["assert.js","sta.js"]],row.path);
}

// Check before running either Script with HostEnsureCanCompileStrings
// allowed. Both pinned files contain precisely a zero-argument new Function.
export function intlPoisonTargetStrings(row,source) {
  intlPoisonTargetMetadata(row,"intlPoisonTarget");
  assert.equal(sha256(source),row.sha256,row.path);
  return true;
}

export function traceIntlPoisonTarget(ctx,script,row,source) {
  intlPoisonTargetStrings(row,source);
  const path = row.path;
  const [service] = plans.get(path);
  const ctor = ctx.Intl[service];
  const fn = Object.getOwnPropertyDescriptor(ctx,"Function");
  const proxy = Object.getOwnPropertyDescriptor(ctx,"Proxy");
  const reflect = Object.getOwnPropertyDescriptor(ctx.Reflect,"construct");
  const steps = [];
  let empty, wrapped, reason, propagated;
  const compile = new Proxy(fn.value,{
    construct(target,args,newTarget) {
      assert.equal(args.length,0,path);
      assert.equal(empty,undefined,path);
      steps.push("compile");
      empty = Reflect.construct(target,args,newTarget);
      assert.equal(typeof empty,"function",path);
      assert.equal(Object.getPrototypeOf(empty),fn.value.prototype,path);
      assert.equal(empty.name,"anonymous",path);
      assert.equal(empty.length,0,path);
      assert.equal(empty.prototype.constructor,empty,path);
      return empty;
    },
  });
  const wrap = new Proxy(proxy.value,{
    construct(target,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],empty,path);
      const handler = args[1];
      assert.deepEqual(Reflect.ownKeys(handler),["get"],path);
      steps.push("proxy");
      handler.get = new Proxy(handler.get,{
        apply(get,self,argv) {
          assert.equal(self,handler,path);
          assert.equal(argv.length,3,path);
          assert.equal(argv[0],empty,path);
          assert.equal(argv[1],"prototype",path);
          assert.equal(argv[2],wrapped,path);
          steps.push("prototype");
          try {
            Reflect.apply(get,self,argv);
          } catch (e) {
            assert.equal(e.constructor,ctx.Test262Error,path);
            assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
            assert.equal(e.message,"",path);
            reason = e;
            throw e;
          }
          assert.fail(path);
        },
      });
      wrapped = Reflect.construct(target,args);
      return wrapped;
    },
  });
  const construct = new Proxy(reflect.value,{
    apply(target,self,args) {
      assert.equal(self,ctx.Reflect,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctor,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Array.prototype,path);
      assert.equal(args[1].length,0,path);
      assert.equal(args[2],wrapped,path);
      steps.push("construct");
      try {
        Reflect.apply(target,self,args);
      } catch (e) {
        assert.ok(reason,path);
        assert.equal(e,reason,path);
        steps.push("propagate");
        propagated = e;
        throw e;
      }
      assert.fail(path);
    },
  });
  try {
    Object.defineProperty(ctx,"Function",{...fn,value:compile});
    Object.defineProperty(ctx,"Proxy",{...proxy,value:wrap});
    Object.defineProperty(ctx.Reflect,"construct",{...reflect,value:construct});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    Object.defineProperty(ctx,"Function",fn);
    Object.defineProperty(ctx,"Proxy",proxy);
    Object.defineProperty(ctx.Reflect,"construct",reflect);
  }
  assert.deepEqual(steps,["compile","proxy","construct","prototype","propagate"],path);
  assert.equal(new Script("custom").runInContext(ctx,{timeout:500}),wrapped,path);
  assert.equal(Object.hasOwn(ctx,"custom"),service === "DisplayNames",path);
  assert.equal(propagated,reason,path);
  // Without the throwing prototype trap the mandatory DisplayNames
  // options check fails, while Segmenter can be initialized.
  if (service === "DisplayNames") {
    assert.throws(() => Reflect.construct(ctor,[],empty),ctx.TypeError,path);
  } else {
    const made = Reflect.construct(ctor,[],empty);
    assert.equal(Object.getPrototypeOf(made),empty.prototype,path);
    assert.equal(typeof Reflect.apply(ctor.prototype.resolvedOptions,made,[]).locale,"string",path);
  }
}
