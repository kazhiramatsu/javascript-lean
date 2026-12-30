import assert from "node:assert/strict";
import { strictGate, observeCompilations } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/strict-function-statements.js",{"sha256":"4e7a4af266296987c0c6fe2f7ab48abf49ec60efa117023d5a11e7bec93838a1","kind":"statement","probes":20,"profile":"smStrictStatement","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictStatement");
export const { permitsEval, verifyEval } = gate;

const f = "function f() { }";
const exp = "(" + f + ")";
const strict = "'use strict'; ";
const pairs = [
  [f, false, false],
  ["{ " + exp + " }", false, false],
  ["if (true) " + f, false, true],
  ["while (true) " + f, true, true],
  ["do " + f + " while (true);", true, true],
  ["for(;;) " + f, true, true],
  ["for(x in []) " + f, true, true],
  ["with(o) " + f, true, true],
  ["switch(1) { case 1: " + f + " }", false, false],
  ["x: " + f, false, true],
  ["try { " + f + " } catch (x) { }", false, false],
  ["if (true) " + exp, false, false],
];
const g = "function g() { }";
const single = [
  [g, false],
  ["if (true) " + g, false],
  [strict + "if (true) " + g, true],
  [strict + "{ " + g + " }", false],
  [strict + "if (true) (" + g + ")", false],
  [strict + "{ (" + g + ") }", false],
].map(([body,error]) => ["function f() { " + body + " }", error]);

export const smStrictStatement = gate.observer((ctx, {path}, spec) => {
  const verify = observeCompilations(ctx, path);
  const direct = ctx.eval;
  const completes = ctx.completesNormally;
  const events = [];
  for (const name of ["f","g"]) assert.equal(name in ctx,false,path);
  ctx.completesNormally = new Proxy(completes, {
    apply(fn, receiver, args) {
      const value = Reflect.apply(fn, receiver, args);
      events.push([[...args], value]);
      return value;
    },
  });
  return result => {
    ctx.completesNormally = completes;
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.equal(spec.probes,pairs.length+single.length+2,path);
    verify([...pairs.flatMap(([code,a,b])=>[[strict+code,b],[code,a]]),...single]);
    assert.deepEqual(events,[f,"{ "+f+" }"].flatMap(
      code=>[[[strict+code],true],[[code],true]]),path);
    for (const name of ["f","g"]) assert.equal(name in ctx,false,path);
  };
});
