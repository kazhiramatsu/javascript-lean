import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const path = "test/staging/sm/Function/strict-arguments.js";
const profile = "argumentIsolation";
const spec = Object.freeze({
  profile,
  dynamic: true,
  sha256: "0a6a2deb76d9a5368b5fbc134b5ab93d4cc52c4551dc786692d4506647cdd5a9",
  probes: 103
});
const cases = new Map([[path,spec]]);
const helpers = new Map([...scripts,
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"]
]);
const gate = pinned(cases,new Map([[profile,{
  flags: ["noStrict"], modes: ["sloppy"], includes: ["compareArray.js"]
}]]),helpers);

export function permitsEval(row,name) {
  return Array.isArray(row.features) && row.features.length === 0 && gate.permitsEval(row,name);
}

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// These are positions in the ordered assertion trace, including the four
// in-function comparisons. The six source sites include three dead
// closures. Only executed sites contribute to the Lean certificate.
const common = ["1","arguments","p = 2","p = 2","arguments[0] = 17","arguments[0] = 17"];
const calls = [
  ...common.map((text,i) => [39+i,"strictEval",text]),
  ...common.map((text,i) => [49+i,"strictNestedEval",text]),
  [97,"strictEvalContainsMutation","code = 17; arguments"],
  [98,"strictEvalContainsMutation","arguments[0] = 17; arguments"],
  [99,"strictEvalContainsMutation","arguments[0] = 17; code"]
];

function sameValue(index) {
  return (index >= 10 && index <= 17) || (index >= 55 && index <= 64) || index === 99;
}

function sourcePlan(source) {
  // This sanity check is deliberately narrower than a parser. It runs
  // after the exact Script and all three harness digests have matched.
  const checks = [...source.matchAll(/^[ \t]*assert\.(sameValue|compareArray)\((.*)$/gm)];
  assert.equal(checks.length,spec.probes,path);
  const actual = [];
  for (const [offset,[,method,expression]] of checks.entries()) {
    const index = offset+1;
    assert.equal(method,sameValue(index) ? "sameValue" : "compareArray",path);
    const site = /^(strictEval|strictNestedEval|strictEvalContainsMutation)\("([^"\\]*)"/.exec(expression);
    if (site) actual.push([index,site[1],site[2]]);
  }
  assert.deepEqual(actual,calls,path);
  assert.equal(source.match(/\beval\(code\)/g)?.length,6,path);
  assert.equal(source.match(/Math\.random\(\)/g)?.length,4,path);
}

const after = [14,16,61,63];

function install(ctx,draw) {
  const label = path + (draw === undefined ? " native" : " draw " + draw);
  const intrinsic = ctx.eval;
  const assertion = ctx.assert;
  const math = ctx.Math;
  const random = math.random;
  const compare = assertion.compareArray;
  const same = assertion.sameValue;
  const arrays = new Set();
  let checks = 0, numbers = 0, observations = 0;
  assert.equal(typeof intrinsic,"function",label);

  // The direct eval binding remains pristine in all three executions.
  function count(fn,isSame) {
    return new Proxy(fn,{
      apply(target,self,args) {
        assert.equal(self,assertion,label);
        assert.equal(args.length,2,label);
        assert.equal(ctx.eval,intrinsic,label);
        assert.equal(sameValue(++checks),isSame,label);
        if (isSame) {
          observations++;
          assert.ok(Object.is(args[0],args[1]),label);
        } else {
          const [actual,expected] = args;
          assert.equal(Object.getPrototypeOf(actual),ctx.Object.prototype,label);
          assert.equal(Object.getPrototypeOf(expected),ctx.Array.prototype,label);
          assert.equal(arrays.has(actual),false,label);
          arrays.add(actual);
          assert.equal(actual.length,expected.length,label);
          for (let i=0;i<actual.length;i++) {
            assert.ok(Object.hasOwn(actual,i),label);
            assert.ok(Object.is(actual[i],expected[i]),label);
          }
        }
        return Reflect.apply(target,self,args);
      }
    });
  }
  assertion.sameValue = count(same,true);
  assertion.compareArray = count(compare,false);
  if (draw !== undefined) {
    math.random = new Proxy(random,{
      apply(_target,self,args) {
        assert.equal(self,math,label);
        assert.equal(args.length,0,label);
        assert.equal(after[numbers++],checks,label);
        return draw;
      }
    });
  }
  return result => {
    assertion.sameValue = same;
    assertion.compareArray = compare;
    if (draw !== undefined) math.random = random;
    assert.equal(result,undefined,label);
    assert.equal(ctx.eval,intrinsic,label);
    assert.equal(ctx.Math.random,random,label);
    assert.equal(checks,spec.probes,label);
    assert.equal(observations,19,label);
    assert.equal(arrays.size,84,label);
    assert.equal(numbers,draw === undefined ? 0 : after.length,label);
  };
}

export const argumentIsolation = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  assert.equal(permitsEval(row,profile),true,row.path);
  assert.equal(mode,"sloppy",row.path);
  sourcePlan(source);
  // The two probes run in fresh, digest-gated contexts. Only the
  // ordinary Script with an unmodified Math.random counts as a mode.
  for (const draw of [0,1-Number.EPSILON]) {
    gate.trace(row,mode,site,source,probe => {
      assert.notEqual(probe.eval,ctx.eval,row.path);
      return install(probe,draw);
    });
  }
  return install(ctx,undefined);
});
