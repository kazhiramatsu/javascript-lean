import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetDefaults.js",{"sha256":"27e695d60c13c5672822b2a31e8ec522499b1b942c462ad7117e53bc4b75e612","kind":"copies","probes":12,"profile":"smTargetDefaults","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smTargetDefaults", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smTargetDefaults") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

export const smTargetDefaults = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const {path} = row;
  gate.requireSource(row,spec,source);
  const intrinsic = ctx.eval;
  const proto = ctx.Function.prototype;
  const original = proto.toString;
  const declarations = ["check","checkInFunction"].map(name => {
    const start = source.indexOf("function "+name+"(");
    assert.ok(start >= 0, path);
    const end = source.indexOf("}", start);
    assert.ok(end > start, path);
    return source.slice(start,end + 1);
  });
  const targets = [], prototypes = new Set();
  let seen = 0, renders = 0;
  function spelling(index) { return declarations[index === 0 ? 0 : 1]; }
  proto.toString = new Proxy(original, {
    apply(fn, receiver, args) {
      assert.equal(seen,4*renders+2,path);
      assert.equal(receiver,targets[2*renders],path);
      assert.equal(args.length,0,path);
      assert.equal(ctx.eval,intrinsic,path);
      const sourceText = Reflect.apply(fn,receiver,args);
      assert.equal(sourceText,spelling(renders),path);
      renders++;
      return sourceText;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(seen < spec.probes,path);
      assert.equal(args.length,2,path);
      assert.equal(ctx.eval,intrinsic,path);
      const pair = Math.floor(seen / 4);
      assert.equal(renders,pair + (seen % 4 >= 2 ? 1 : 0),path);
      if (seen % 2 === 0) {
        const [actual,expected] = args;
        assert.equal(typeof actual,"function",path);
        assert.equal(actual,expected,path);
        assert.equal(Object.getPrototypeOf(actual),proto,path);
        assert.equal(Object.hasOwn(actual,"toString"),false,path);
        assert.equal(actual.name,pair === 0 ? "check" : "checkInFunction",path);
        assert.equal(actual.length,1,path);
        assert.equal(Reflect.apply(original,actual,[]),spelling(pair),path);
        assert.ok(!targets.includes(actual),path);
        targets.push(actual);
        assert.equal(actual.prototype.constructor,actual,path);
        assert.ok(!prototypes.has(actual.prototype),path);
        prototypes.add(actual.prototype);
      } else {
        assert.equal(args[0],undefined,path);
        assert.equal(args[1],undefined,path);
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      ++seen;
      return out;
    }
  });
  return result => {
    proto.toString = original;
    assert.equal(ctx.eval,intrinsic,path);
    assert.equal(seen,spec.probes,path);
    assert.equal(renders,3,path);
    assert.equal(targets.length,6,path);
    assert.equal(prototypes.size,6,path);
    assert.equal(targets[0],ctx.check,path);
    assert.equal(targets[1],new Script("evaldCheck").runInContext(ctx,{timeout:1000}),path);
    assert.equal(Object.getPrototypeOf(result),ctx.testInFunction.prototype,path);
    assert.equal(Reflect.ownKeys(result).length,0,path);
  };
});
