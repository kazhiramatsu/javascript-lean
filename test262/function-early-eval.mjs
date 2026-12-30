import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const ordinary = "functionEarlyEval";
const sloppy = "functionEarlyEvalSloppy";
const cases = new Map([
  ["test/staging/sm/Function/arrow-has-duplicated.js", {"sha256":"856feca9f45ab0d0ed818c6125e71921d0dadefcfe8041c4176d6f0dc9a9191b","profile":"functionEarlyEvalSloppy","dynamic":true,"probes":2,"callbacks":["dba2f4848f3600fbfd6f899678bd005883c15735d0699dc6cd665e2c6ef5ac9d","fc5bcaeda117a6a052f6caab9cb64c879f1516b05e5853c7130a4802d7f27443"]}],
  ["test/staging/sm/Function/line-terminator-before-arrow.js", {"sha256":"4a9eea2883a06b9ac48caca86caf4aecb3f05f8d0ce45acb4a4a9bd750b5beec","profile":"functionEarlyEval","dynamic":true,"probes":7,"callbacks":["d10ff3750641f0fc99689c944e20e50c0df264dc8d2d9d935798c6cb19e42be9","8b5db09dce28b715515403ee467f295cad71117bf1425d8bd112eafaeb42d81e","e2e74f4dfadd4f50867bff5aa960e410a7033e83f6b42293d25cec4e93ad9062","76882f095f794be30b13440f022cc4b88148e190daa0efe3f12698b0cfa88ec0","c2aebca202e2cfc953fac41d2bde1f6d977b17bd754b6c7dca77c977315bcc65","1ece650f7186f0402350ec769face72787166b76210c81cb1b40aa15e2374b61","8347972eb7d4e80b03663c39cfd1c6bd771cf2fc1a64d65ea26febf41b3c42bd"]}],
  ["test/staging/sm/Function/method-has-duplicated.js", {"sha256":"441c733490672b6f4c4ac6480b7aa1d75f3b2e956c4619d548fd740f67b1c1fe","profile":"functionEarlyEval","dynamic":true,"probes":2,"callbacks":["8c157ec27a67b985f8d810f1e0a2d78d858915a8f4a0a031f2238cba3d4356ba","42b2e3b7814fdfb3a8670d6ba428c1eecd07e1ea310bac781a1b79486753c232"]}],
  ["test/staging/sm/Function/parameter-redeclaration.js", {"sha256":"eda426b6702974c8e503a96ffc6028d286355dfae67fb22f97d62d2e2a9638b2","profile":"functionEarlyEval","dynamic":true,"probes":2,"callbacks":["c77f74be560082df79a101e165a5becc2e7484b62710d1d637ccba3a8fd7d10c","36e25700d073dc5ecc38527441e6879337eb6bc863577fa42a5b1ce68fe8ead3"]}],
  ["test/staging/sm/Function/rest-has-duplicated.js", {"sha256":"6b8813486923c0065f38d77d049b04043221313ca2ea6320b803e847a32d77ea","profile":"functionEarlyEvalSloppy","dynamic":true,"probes":2,"callbacks":["f166a9a101af60e7bf97699afc235e75896b1a5a2c7511b50fa5b1586427b02c","c95a2b2e6840d72850841e7c0dbe6fc4073c798cdf6a40ff68256277e1574d4d"]}]
]);
const gate = pinned(cases,new Map([
  [ordinary,{flags:[],modes:["sloppy","strict"]}],
  [sloppy,{flags:["noStrict"],modes:["sloppy"]}]
]));

export function verifyEval(row,profile,harness) {
  if (profile !== ordinary && profile !== sloppy) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,profile,harness),true,row.path);
  return true;
}
export const permitsEval = gate.permitsEval;

// Interpose on the assertion and its callable argument only. A proxy
// around eval itself would turn the direct eval into an indirect one.
function monitor(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  const label = row.path + " [" + mode + "]";
  const original = ctx.assert.throws;
  const intrinsic = ctx.eval;
  const identity = ctx.SyntaxError;
  const spell = ctx.Function.prototype.toString;
  let cursor = 0;
  const errors = new Set();
  ctx.assert.throws = new Proxy(original,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,label);
      assert.equal(args.length,2,label);
      assert.equal(args[0],identity,label);
      assert.equal(ctx.eval,intrinsic,label);
      assert.equal(typeof args[1],"function",label);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Function.prototype,label);
      assert.ok(cursor < spec.probes,label);
      const text = Reflect.apply(spell,args[1],[]);
      assert.equal(sha256(text),spec.callbacks[cursor],label);
      let calls = 0, caught;
      const probe = new Proxy(args[1],{
        apply(target,receiver,params) {
          assert.equal(++calls,1,label);
          assert.equal(params.length,0,label);
          try {
            return Reflect.apply(target,receiver,params);
          } catch (e) {
            caught = e;
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[identity,probe]);
      assert.equal(calls,1,label);
      assert.equal(Object.getPrototypeOf(caught),identity.prototype,label);
      assert.equal(caught.constructor,identity,label);
      assert.equal(errors.has(caught),false,label);
      errors.add(caught);
      cursor++;
      return result;
    }
  });
  return result => {
    ctx.assert.throws = original;
    assert.equal(result,undefined,label);
    assert.equal(ctx.eval,intrinsic,label);
    assert.equal(ctx.SyntaxError,identity,label);
    assert.equal(cursor,spec.probes,label);
    assert.equal(errors.size,spec.probes,label);
  };
}
const observer = name =>
  makeObserver(new Map([...cases].filter(([,spec])=>spec.profile === name)),monitor);
export const functionEarlyEval = observer(ordinary);
export const functionEarlyEvalSloppy = observer(sloppy);
