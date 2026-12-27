// Check the boundary between argument evaluation, option validation
// and host loading, including Scripts that never reach the host.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";
import { completionMonitor } from "./jobs.mjs";
import counts from "./option-observations.json" with { type: "json" };

const argumentError = "test/language/expressions/dynamic-import/assign-expr-get-value-abrupt-throws.js";
export const noRequest = p => p === "dynamicArgumentAbrupt" || p === "dynamicOptionAbrupt" || p === "asyncDynamicOptionFault";
export const synchronousOptions = p => p === "dynamicArgumentAbrupt" || p === "dynamicOptionAbrupt" || p === "dynamicOptionOrder";
export const optionCounts = Object.freeze(counts);

export const optionScripts = Object.freeze(["asyncDynamicOptionLoad", "asyncDynamicOptionLoadSloppy"]);
export const optionScript = row => row.flags.includes("noStrict") ? "asyncDynamicOptionLoadSloppy" : "asyncDynamicOptionLoad";
export const optionFixture = json => json ? "./2nd-param_FIXTURE.json" : "./2nd-param_FIXTURE.js";

export function loadOptions(row, profile) {
  assert.equal(profile, optionScript(row), row.path);
  const sloppy = profile.endsWith("Sloppy");
  assert.deepEqual([row.phase, row.type], ["positive", null], row.path);
  assert.deepEqual(row.flags, sloppy ? ["async", "noStrict"] : ["async"], row.path);
  assert.deepEqual(row.modes, sloppy ? ["sloppy"] : ["sloppy", "strict"], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", "doneprintHandle.js"], row.path);
  assert.deepEqual(row.features.slice(0,2), ["dynamic-import", "import-attributes"], row.path);
  assert.ok(["", "async-functions", "Symbol,BigInt", "Symbol,Proxy", "json-modules,Symbol,Proxy"]
    .includes(row.features.slice(2).join(",")), row.path);
  const expected = optionCounts[row.path];
  const json = row.features.includes("json-modules");
  assert.ok(expected && [1,2].includes(expected.requests), row.path);
  assert.equal(expected.throws, 0, row.path);
  assert.equal(expected.result, json ? "undefined" : "promise", row.path);
  assert.ok(json ? expected.requests === 1 && expected.sameValue === 3 :
    expected.sameValue === expected.requests || (expected.requests === 1 && expected.sameValue === 2), row.path);
  return { ...expected, json, fixture: optionFixture(json) };
}

// The JSON proxy must have been read before the first async handler.
// A generator can instead expose an unassigned binding at suspension.
export function optionAssertions(ctx, test) {
  const { load, path } = test;
  const values = [];
  const early = load.json ? [1, "type"] : load.sameValue > load.requests ? [undefined] : [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(target, receiver, args) {
      const result = Reflect.apply(target, receiver, args);
      values.push(args[0]);
      return result;
    },
  });
  return (result) => {
    assert.deepEqual(values, early, path);
    if (load.json) {
      assert.equal(result, undefined, path);
      assert.deepEqual(Array.from(ctx.log), ["type"], path);
    } else assert.ok(types.isPromise(result), path);
    return async () => {
      if (!load.json) await fulfilled(result, path);
      assert.deepEqual(values, [...early, ...Array(load.requests).fill(262)], path);
    };
  };
}

async function fulfilled(result, path) {
  const marker = {};
  const value = await Promise.race([result, setImmediate(marker)]);
  assert.equal(value, undefined, path);
}

export function validateOptions(row, profile) {
  assert.ok(noRequest(profile) || synchronousOptions(profile), row.path);
  const async = profile === "asyncDynamicOptionFault";
  assert.equal(row.phase, "positive", row.path);
  assert.equal(row.type, null, row.path);
  assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
  assert.deepEqual(row.flags, async ? ["async"] : [], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js", "sta.js", ...(async ? ["doneprintHandle.js"] : [])], row.path);
  if (profile === "dynamicArgumentAbrupt") {
    assert.equal(row.path, argumentError);
    assert.deepEqual(row.features, ["dynamic-import"], row.path);
    return;
  }
  assert.deepEqual(row.features.slice(0,2), ["dynamic-import", "import-attributes"], row.path);
  if (async) assert.ok(["", "Symbol,BigInt", "Proxy"].includes(row.features.slice(2).join(",")), row.path);
  else assert.equal(row.features.length, 2, row.path);
}

export function optionCases(cases) {
  return cases.flatMap(({ row, profile, source, dependencies }) => {
    validateOptions(row, profile);
    const handled = profile === "dynamicOptionOrder";
    assert.deepEqual(dependencies, handled ? [] : undefined, row.path);
    const expected = optionCounts[row.path];
    const argument = profile === "dynamicArgumentAbrupt";
    if (argument) assert.deepEqual(expected, { sameValue: 0, throws: 2 }, row.path);
    else assert.ok(expected && expected.sameValue > 0 && [0,1].includes(expected.throws), row.path);
    return row.modes.map(mode => ({
      path: row.path, mode, source, harness: row.harness,
      options: expected, handled, argument, asynchronous: profile === "asyncDynamicOptionFault",
    }));
  });
}

export async function checkOptions(ctx, test) {
  const { path, mode, asynchronous, source } = test;
  const complete = asynchronous ? completionMonitor(ctx, path, false, undefined, false, true) : null;
  const observed = { sameValue: 0, throws: 0 }, values = [];
  for (const key of Object.keys(observed)) {
    ctx.assert[key] = new Proxy(ctx.assert[key], {
      apply(target, receiver, args) {
        const value = Reflect.apply(target, receiver, args);
        observed[key]++;
        if (test.handled && key === "sameValue") values.push([args[0], args[1]]);
        if (test.argument && key === "throws") values.push(args[0]);
        return value;
      },
    });
  }
  const requests = [];
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const script = new Script(text, {
    filename: path,
    importModuleDynamically(name, referrer, attributes) {
      requests.push({ name, referrer, attributes });
      throw new Error(test.handled ? "refused bare name" : "unexpected dynamic import");
    },
  });
  const result = script.runInContext(ctx, { timeout: 1000 });
  if (test.argument) assert.deepEqual(values, [ctx.Test262Error,ctx.ReferenceError], path);
  if (test.handled) {
    assert.deepEqual(requests.map(r => r.name), ["1"], path);
    assert.equal(requests[0].referrer, script, path);
    assert.deepEqual(Reflect.ownKeys(requests[0].attributes), [], path);
    assert.deepEqual(Array.from(ctx.log), ["first", "second"], path);
    assert.deepEqual(values, [[2,2],["first","first"],["second","second"]], path);
  } else assert.deepEqual(requests, [], path);
  if (complete) {
    assert.ok(types.isPromise(result), path);
    await complete();
    // Check settlement only after the unhandled-rejection checkpoint.
    await fulfilled(result, path);
  } else {
    assert.equal(result, undefined, path);
    await setImmediate();
  }
  assert.equal(requests.length, Number(test.handled), path);
  if (test.handled) assert.deepEqual(Array.from(ctx.log), ["first","second"], path);
  assert.deepEqual(observed, test.options, path);
}
