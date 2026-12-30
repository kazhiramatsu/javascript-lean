import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetProxyNative.js",{"sha256":"2f94c0206faa7764c9e3d525f2aadcb6ff40ce3b2b00d131037a06daaf6a140d","kind":"proxy","probes":0,"profile":"smArrayTarget"}],
]);


function verifyArray(value, ctor, proto, path) {
  assert.equal(ctor.isArray(value),true,path);
  assert.equal(types.isProxy(value),false,path);
  assert.equal(Object.getPrototypeOf(value),proto,path);
  assert.deepEqual(Reflect.ownKeys(value),["length"],path);
  const d = Object.getOwnPropertyDescriptor(value,"length");
  assert.equal(d.value,0,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,false,path);
}

export const smArrayTarget = makeObserver(cases,(ctx,row) => {
  const { path } = row, ctor = ctx.Array, proto = ctor.prototype;
  assert.equal("proxyToArray" in ctx,false,path);
  return result => {
    const proxy = ctx.proxyToArray;
    assert.equal(types.isProxy(proxy),true,path);
    assert.equal(typeof proxy,"function",path);
    assert.notEqual(proxy,ctor,path);
    assert.equal(proxy.prototype,proto,path);
    verifyArray(result,ctor,proto,path);
    assert.equal(result instanceof proxy,true,path);
    // Check forwarding with a distinguishable prototype too. This control
    // runs after the unmodified Script, independently of its completion.
    const alt = new Script("(function Alternate() {})").runInContext(ctx,{timeout:1000});
    assert.notEqual(alt.prototype,proto,path);
    const other = Reflect.construct(proxy,[],alt);
    verifyArray(other,ctor,alt.prototype,path);
    assert.notEqual(other,result,path);
    assert.equal(other instanceof alt,true,path);
    assert.equal(other instanceof ctor,false,path);
  };
});
