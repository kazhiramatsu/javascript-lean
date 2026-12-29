import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/property-accessors/S11.2.1_A1.2.js",{"sha256":"a555d1e595b1ab353d4fc267bd5c3a65a84b7de8e76e8363771a9b5b4dccf2ad","profile":"evalSpacing","kind":"bracket","probes":0,"dynamic":true}],
  ["test/language/expressions/typeof/syntax.js",{"sha256":"9ff2b4cec522780ce92e0a6ed2f67b1b0ed5fa76b3414a582a5fad1e231751e4","profile":"evalSpacing","kind":"type","probes":11,"dynamic":true}],
]);

const profiles = new Map([
  ["evalSpacing",{flags:[],modes:["sloppy","strict"]}],
]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const spaces = ["0009","000B","000C","0020","00A0","000A","000D","2028","2029"]
  .map(n => "\\u" + n);
const gaps = [...spaces,spaces.join("")];

// A separate authenticated realm keeps the direct eval callee untouched.
// Observe both reads on every comparison or the write/read order for x.
function extra(ctx,path,mode,spec) {
  const events = [];
  if (spec.kind === "bracket") {
    const original = ctx.Number;
    ctx.Number = new Proxy(original,{
      get(target,key,receiver) {
        const value = Reflect.get(target,key,receiver);
        assert.equal(key,"POSITIVE_INFINITY",path);
        assert.equal(value,Infinity,path);
        events.push("read");
        return value;
      }
    });
  } else {
    let slot = 13;
    Object.defineProperty(ctx,"x",{
      configurable:true,
      get() { events.push("get"); return slot; },
      set(value) {
        assert.equal(value,0,path);
        events.push("set");
        slot = value;
      }
    });
  }
  const plan = spec.kind === "bracket" ? ["read","read"] :
    mode === "sloppy" ? ["set","get"] : [];
  return value => {
    assert.equal(value,undefined,path);
    assert.equal(events.length,gaps.length * plan.length,path);
    for (let i = 0; i < events.length; i++) assert.equal(events[i],plan[i % plan.length],path);
  };
}

export const evalSpacing = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const path = row.path;
  assert.equal("x" in ctx,false,path);
  const original = ctx.eval;
  const number = ctx.Number;
  const probes = literalProbes(ctx,path);
  const noThrow = noFailure(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    noThrow();
    assert.equal(ctx.eval,original,path);
    assert.equal(ctx.Number,number,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(number,"POSITIVE_INFINITY"),
      { value:Infinity, writable:false, enumerable:false, configurable:false },path);
    if (spec.kind === "type") {
      for (const [i,gap] of gaps.entries()) {
        probes.same("number","#" + (i+1) + ": var x = 0; typeof" + gap + 'x; x === "number".');
      }
      probes.same("number","applied with grouping operator enclosing operand");
    }
    probes.finish(spec.probes);
    const written = spec.kind === "type" && mode === "sloppy";
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"x"),written ?
      { value:0, writable:true, enumerable:true, configurable:true } : undefined,path);
    trace(row,mode,spec,source,t => extra(t,path,mode,spec));
  };
});
