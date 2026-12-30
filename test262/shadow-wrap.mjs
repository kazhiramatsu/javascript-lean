import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/WrappedFunction/length-throws-typeerror.js",{"sha256":"d8b47a4bb3183e5e1b30df442f0885e973c67cbfd5d2eecbfdf3e3348ec00598","kind":"badLength","probes":2,"profile":"shadowWrap","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/WrappedFunction/length.js",{"sha256":"4784fd298a00982c55de88e8ac9a3c3edecc106b994b6d1ee8c8c38e0f6aac64","kind":"length","probes":6,"profile":"shadowWrapProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/WrappedFunction/name-throws-typeerror.js",{"sha256":"46ddc941a5b7084efcd66f9924530b91dd88aee6ede818d5a61851aaf4aa8936","kind":"badName","probes":2,"profile":"shadowWrap","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/WrappedFunction/name.js",{"sha256":"0bfd658ec96e1216cea0d9110c5bc766f2a6175ab9bb53ed1b6de0a225484808","kind":"name","probes":13,"profile":"shadowWrapProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/WrappedFunction/throws-typeerror-on-revoked-proxy.js",{"sha256":"900f82982e22ac4fa02092d83d65dabfbedaf8d22ac7bc53933be2da16068b38","kind":"late","probes":2,"profile":"shadowWrap","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/throws-typeerror-wrap-throwing.js",{"sha256":"d762375e3d522a284172e99e9b3fcb40c23ef1a45a163703be0f68441e8939cf","kind":"broken","probes":5,"profile":"shadowWrap","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const T = ctx.TypeError;
  const proto = ctx.Function.prototype;
  const properties = kind === "length" || kind === "name";
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),properties ? true : undefined);
  if (!trace) return;
  const events = finish(record,["sameValue",...Array(record.probes-1).fill(
    properties ? "verifyProperty" : "throws")]);
  assert.equal(events[0].args[0],"function");
  if (!properties) {
    const seen = errors(Array(record.probes-1).fill(T));
    assert.equal(new Set(seen).size,seen.length);
    for (const e of seen) assert.equal(Object.getPrototypeOf(e),T.prototype);
    return;
  }
  errors([]);
  const values = kind === "length" ? [2,0,Infinity,0,0] : ["fn","bar",...Array(10).fill("")];
  const wrappers = new Set();
  assert.equal(events.length,values.length+1);
  for (const [index,value] of values.entries()) {
    const [wrapped,k,d] = events[index+1].args;
    assert.equal(typeof wrapped,"function");
    assert.equal(Object.getPrototypeOf(wrapped),proto);
    assert.equal(k,kind);
    assert.ok(Object.is(d.value,value));
    assert.equal(d.writable,false);
    assert.equal(d.enumerable,false);
    assert.equal(d.configurable,true);
    // verifyProperty ran the deletion check with no restore option.
    assert.equal(Object.hasOwn(wrapped,k),false);
    wrappers.add(wrapped);
  }
  assert.equal(wrappers.size,values.length);
}
export const shadowWrap = {cases,observe};
