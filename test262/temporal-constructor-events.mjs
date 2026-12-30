import assert from "node:assert/strict";
import { Script } from "node:vm";
import { monitorBags } from "./temporal-bag-events.mjs";

export function constructorEventsSite(path) {
  if (path === "test/built-ins/Temporal/PlainDateTime/order-of-operations.js") {
    return {profile:"temporalConstructorEvents",features:["Temporal"]};
  }
}

export function observeConstructorEvents({path},script,ctx) {
  const observed = monitorBags(ctx,path,{allowStandalone:true});
  const {T,H,standalone,bags,events,comparisons} = observed;
  const proto = new Script("Array.prototype").runInContext(ctx,{timeout:1000});
  let mapped, result, checks = 0;
  proto.map = new Proxy(proto.map,{
    apply(fn,self,args) {
      if (self.length !== 9 || args[0]?.length !== 2 || mapped) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      assert.ok(Array.isArray(self),path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(standalone.length,9,path);
      for (let i = 0; i < 9; i++) {
        const item = standalone[i];
        assert.equal(item.value,self[i],path);
        assert.equal(item.label,"(argument " + i + ")",path);
        assert.equal(item.wrapper,out[i],path);
      }
      mapped = out;
      return out;
    },
  });
  T.PlainDateTime = new Proxy(T.PlainDateTime,{
    construct(fn,args,target) {
      assert.equal(target,T.PlainDateTime,path);
      assert.equal(result,undefined,path);
      assert.ok(mapped,path);
      assert.equal(args.length,10,path);
      assert.equal(args[9],"iso8601",path);
      for (let i = 0; i < 9; i++) assert.equal(args[i],mapped[i],path);
      assert.equal(events.length,0,path);
      result = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(result),fn.prototype,path);
      assert.deepEqual(events,standalone.flatMap(({label}) =>
        ["get " + label + ".valueOf","call " + label + ".valueOf"]),path);
      return result;
    },
  });
  H.assertPlainDateTime = new Proxy(H.assertPlainDateTime,{
    apply(fn,self,args) {
      assert.ok(result,path);
      assert.equal(args[0],result,path);
      assert.equal(args.length,11,path);
      assert.equal(comparisons.length,1,path);
      checks++;
      return Reflect.apply(fn,self,args);
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(checks,1,path);
  assert.equal(bags.length,0,path);
  assert.equal(events.length,0,path);
  assert.equal(observed.wrappers.size,9,path);
  assert.equal(comparisons.length,1,path);
  assert.equal(comparisons[0].length,18,path);
}
