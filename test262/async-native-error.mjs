import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Set([
  "test/built-ins/Function/prototype/toString/S15.3.4.2_A12.js",
  "test/built-ins/Function/prototype/toString/S15.3.4.2_A13.js",
  "test/built-ins/Function/prototype/toString/S15.3.4.2_A14.js",
  "test/built-ins/Function/prototype/toString/S15.3.4.2_A16.js",
  "test/built-ins/Function/prototype/toString/proxy-non-callable-throws.js"
]);
const identify = new Script("TypeError",{filename:"native-error-constructor.js"});

export function asyncNativeErrorMetadata(row,profile) {
  assert.equal(profile,"asyncNativeError",row.path);
  assert.ok(cases.has(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js"],row.path);
}

export function monitorAsyncNativeError(ctx,row) {
  const expected = identify.runInContext(ctx,{timeout:1000});
  const original = ctx.assert.throws;
  const events = [];
  const hook = new Proxy(original,{
    apply(fn,receiver,args) {
      const [constructor,callback] = args;
      const event = {constructor,args,attempts:0,failures:[],ok:false};
      events.push(event);
      const observed = new Proxy(callback,{
        apply(callable,self,actuals) {
          ++event.attempts;
          try {
            return Reflect.apply(callable,self,actuals);
          } catch (error) {
            event.failures.push(error);
            throw error;
          }
        }
      });
      const forwarded = [constructor,observed,...args.slice(2)];
      const result = Reflect.apply(fn,receiver,forwarded);
      event.ok = true;
      event.result = result;
      return result;
    }
  });
  ctx.assert.throws = hook;
  return completion => {
    const path = row.path;
    assert.equal(ctx.assert.throws,hook,path);
    ctx.assert.throws = original;
    assert.equal(completion,undefined,path);
    assert.equal(events.length,1,path);
    const event = events[0];
    assert.equal(event.constructor,expected,path);
    assert.equal(event.args.length,path.endsWith("proxy-non-callable-throws.js") ? 2 : 3,path);
    if (event.args.length === 3) assert.equal(typeof event.args[2],"string",path);
    assert.equal(event.attempts,1,path);
    assert.equal(event.failures.length,1,path);
    assert.equal(event.failures[0].constructor,expected,path);
    assert.equal(Object.getPrototypeOf(event.failures[0]),expected.prototype,path);
    assert.equal(event.ok,true,path);
    assert.equal(event.result,undefined,path);
  };
}
