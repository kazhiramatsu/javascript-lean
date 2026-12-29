import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/not-constructor.js",{"sha256":"4b61d6c6be8588bcd88e6a2091caa7ea9f4ef49168f56b5e777c2a81941e0701","kind":"evalNew","probes":6,"profile":"shadowGateCtor","features":["ShadowRealm","Reflect.construct"],"harness":["assert.js","sta.js","isConstructor.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/throws-when-argument-is-not-a-string.js",{"sha256":"2ca8dae983de302dc24a36aa5c0a3cfdf088355d2cdaf9022b7f316474b89a8b","kind":"nonString","probes":9,"profile":"shadowGate","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/validates-realm-object.js",{"sha256":"cf5925d10a4425f4d6f5c589573babd10e492c77b99393b65834fcb40b7993aa","kind":"evalReceiver","probes":2,"profile":"shadowGate","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/not-constructor.js",{"sha256":"9345493bb66a271a5486e017d0e5e6a7d7a9149bc78bb125c764989adb465f05","kind":"importNew","probes":5,"profile":"shadowGateCtor","features":["ShadowRealm","Reflect.construct"],"harness":["assert.js","sta.js","isConstructor.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/specifier-tostring.js",{"sha256":"c4155aa1af7474d1b2c84ec1dc54b6e0214fdc94bca7dfbf815e293ed3dcb1cb","kind":"specifier","probes":7,"profile":"shadowGate","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/throws-if-exportname-not-string.js",{"sha256":"a5273544caea62281588331df3fed48d9be4102fae386b4f1b24c6eb9b83b92e","kind":"exportName","probes":3,"profile":"shadowGate","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/validates-realm-object.js",{"sha256":"4d43c7b3ee1509a4904d006c9e58bb9ee88ddecc00ac71c53729380dc8285150","kind":"importReceiver","probes":2,"profile":"shadowGate","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);

const read = (ctx,expression) => new Script(expression).runInContext(ctx,{timeout:1000});

function intercept(ctx,kind) {
  const symbol = ctx.Symbol.toPrimitive;
  const keys = kind === "specifier" ? ["valueOf","toString",symbol] : ["toString"];
  return phase => {
    if (kind !== "specifier" && kind !== "exportName") return;
    const obj = read(ctx,kind);
    assert.equal(read(ctx,"count"),0);
    assert.equal(Object.getPrototypeOf(obj),kind === "specifier" ? null : ctx.Object.prototype);
    const calls = [];
    const methods = [];
    for (const key of keys) {
      if (!Object.hasOwn(obj,key)) continue;
      const method = obj[key];
      assert.equal(typeof method,"function");
      methods.push([key,method]);
      obj[key] = new Proxy(method,{
        apply(f,r,args) {
          assert.equal(r,obj);
          assert.deepEqual([...args],key === symbol ? ["string"] : []);
          try { return Reflect.apply(f,r,args); }
          catch (e) { calls.push({key,e}); throw e; }
        },
      });
    }
    const naming = kind === "exportName";
    assert.equal(methods.length,naming ? 1 : phase+1);
    return thrown => {
      for (const [key,method] of methods) obj[key] = method;
      assert.equal(read(ctx,"count"),naming ? 0 : 1);
      assert.equal(calls.length,naming ? 0 : 1);
      if (!naming) {
        assert.equal(calls[0].key,keys[phase]);
        assert.equal(calls[0].e,thrown);
      }
    };
  };
}

function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const proto = ctx.ShadowRealm.prototype;
  const typeError = ctx.TypeError;
  const testError = ctx.Test262Error;
  const errors = trace && traceThrows(ctx,intercept(ctx,kind));
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  const instance = read(ctx,"r");
  assert.equal(Object.getPrototypeOf(instance),proto);
  if (kind === "exportName" || kind === "specifier")
    assert.equal(read(ctx,"count"),kind === "exportName" ? 0 : 1);
  if (!trace) return;
  const same = "sameValue", fail = "throws";
  const order = {
    evalNew:[same,"isConstructor",same,fail,fail,same],
    importNew:[same,"isConstructor",same,fail,fail],
    exportName:[same,fail,same],
    specifier:[same,fail,same,fail,same,fail,same],
    evalReceiver:[same,fail],
    importReceiver:[same,fail],
    nonString:[same,...Array(8).fill(fail)],
  }[kind];
  const events = finish(record,order);
  const caught = errors(order.filter(n=>n===fail).map(()=>kind === "specifier" ? testError : typeError));
  if (kind === "specifier") assert.equal(new Set(caught).size,3);
  if (kind === "evalNew" || kind === "importNew") {
    assert.equal(events[1].args[0],kind === "evalNew" ? proto.evaluate : proto.importValue);
    assert.equal(events[1].result,false);
    if (kind === "evalNew") assert.equal(events.at(-1).args[0],0);
  }
}
export const shadowGate = {cases,observe};
