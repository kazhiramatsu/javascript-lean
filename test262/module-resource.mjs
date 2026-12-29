import assert from "node:assert/strict";
import vm from "node:vm";
import { setImmediate } from "node:timers/promises";

const cases = new Map([
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-disposed-at-end-of-imported-module.js", "provider"],
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-disposed-at-end-of-module.js", "self"],
  ["test/language/statements/await-using/initializer-Symbol.dispose-disposed-at-end-of-imported-module.js", "provider"],
  ["test/language/statements/await-using/initializer-Symbol.dispose-disposed-at-end-of-module.js", "self"],
  ["test/language/statements/await-using/syntax/await-using-allowed-at-top-level-of-module.js", "bare"],
  ["test/language/statements/await-using/syntax/await-using.js", "blocks"],
  ["test/language/statements/using/initializer-disposed-at-end-of-imported-module.js", "provider"],
  ["test/language/statements/using/initializer-disposed-at-end-of-module.js", "self"],
  ["test/language/statements/using/syntax/using-allowed-at-top-level-of-module.js", "bare"],
  ["test/language/statements/using/syntax/using.js", "blocks"],
  ["test/staging/explicit-resource-management/await-using-in-top-level-module.js", "bare"],
]);

export const resourceMessage = "resource should be disposed once imported module evaluation finishes";
export const exportedResource = path => cases.get(path) === "provider";
export const resourceDifferences = [...cases.keys()].filter(exportedResource).sort();

export function resourceProfile(path) {
  const site = cases.get(path);
  if (site) return site === "self" || site === "provider" ? "moduleResourceHook" : "moduleResourceScope";
}

export function resourceMetadata(row, profile) {
  const { path } = row;
  assert.equal(resourceProfile(path), profile, path);
  const hook = profile === "moduleResourceHook";
  assert.equal(row.phase, "positive", path);
  assert.equal(row.type, null, path);
  assert.deepEqual(row.modes, ["module"], path);
  assert.deepEqual(row.includes, [], path);
  assert.deepEqual(row.flags, hook ? ["module","async"] : ["module"], path);
  assert.deepEqual(row.harness, ["assert.js","sta.js",...(hook ? ["doneprintHandle.js"] : [])], path);
  const tla = hook && path.includes("/await-using/");
  assert.deepEqual(row.features, ["explicit-resource-management",...(tla ? ["top-level-await"] : [])], path);
  return cases.get(path);
}

export function resourceAssertions(ctx, test) {
  const { path, resource } = test;
  const seen = [];
  const capture = (target, receiver, args) => {
    // Materialize the argument list in the observer's realm. Preserve
    // the identity of each element when comparing the bound resource.
    seen.push(Array.from(args));
    return Reflect.apply(target, receiver, args);
  };
  if (resource === "provider") ctx.assert = new Proxy(ctx.assert, {apply: capture});
  else ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {apply: capture});
  return () => {
    if (resource === "provider") {
      assert.equal(seen.length, 1, path);
      assert.deepEqual(seen[0], [!test.exportFailure,resourceMessage], path);
    } else if (resource === "self") {
      assert.deepEqual(seen.map(args => args.slice(0,2)), [[false,false],[false,false]], path);
    } else if (resource === "blocks") {
      assert.equal(seen.length, 2, path);
      assert.deepEqual(seen[0], [null,null], path);
      const [obj,other] = seen[1];
      assert.equal(obj, other, path);
      assert.equal(typeof obj[vm.runInContext("Symbol.dispose", ctx)], "function", path);
    } else assert.equal(seen.length, 0, path);
    for (const name of ["disposed","resource","_","obj","x","z"]) {
      assert.ok(!(name in ctx), path);
    }
  };
}

export function resourceResults(test, ctx, entry, requests, opened, modules) {
  const { path, resource, dependencies } = test;
  assert.deepEqual(requests, [], path);
  assert.equal(dependencies.length, resource === "provider" ? 1 : 0, path);
  const names = dependencies.map(d => d.specifier);
  assert.deepEqual(entry.moduleRequests.map(r => r.specifier), names, path);
  assert.deepEqual([...opened], names, path);
  assert.equal(modules.size, 1 + names.length, path);
  if (resource !== "provider") return;
  const provider = modules.get(names[0]);
  assert.equal(provider.status, "evaluated", path);
  assert.deepEqual(provider.moduleRequests, [], path);
  const exports = provider.namespace;
  assert.deepEqual(Object.keys(exports), ["disposed","resource"], path);
  assert.equal(exports.disposed, !test.exportFailure, path);
  const key = vm.runInContext(path.includes("Symbol.asyncDispose") ? "Symbol.asyncDispose" : "Symbol.dispose", ctx);
  assert.deepEqual(Reflect.ownKeys(exports.resource), [key], path);
  assert.equal(typeof exports.resource[key], "function", path);
}

// A failed assertion alone cannot identify this disagreement. Confirm
// the exact provider, the unchanged export and the absence of $DONE.
export async function verifyExportFailure(ctx, test, {parse,link,evaluate,verifyRequests}) {
  const { path } = test;
  assert.ok(exportedResource(path) && test.resource === "provider", path);
  assert.equal(test.engine, process.version, path);
  const verify = resourceAssertions(ctx, test);
  const done = [], printed = [];
  ctx.print = value => printed.push(value);
  ctx.$DONE = new Proxy(ctx.$DONE, {
    apply(target, receiver, args) {
      done.push(Array.from(args));
      return Reflect.apply(target,receiver,args);
    },
  });
  const mod = parse();
  link(mod);
  assert.equal(mod.status, "linked", path);
  let failure;
  try { await evaluate(mod); }
  catch (err) { failure = err; }
  await setImmediate();
  assert.equal(mod.status, "errored", path);
  assert.equal(mod.error, failure, path);
  assert.ok(failure instanceof ctx.Test262Error && failure.constructor === ctx.Test262Error, path);
  assert.equal(failure.message, resourceMessage, path);
  verifyRequests();
  verify();
  assert.deepEqual(done, [], path);
  assert.deepEqual(printed, [], path);
}
