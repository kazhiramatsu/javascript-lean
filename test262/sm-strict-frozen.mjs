import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observePredicates, raisesType } from "./sm-strict-writes.mjs";

const cases = new Map([
  ["test/staging/sm/strict/8.12.7-2.js",{"sha256":"c9014201d4e36dce1e7fdc81b91dfb9354a600348194581fdc51c15e0d8dea4d","kind":"frozen","probes":2,"profile":"smStrictFrozen","dynamic":true}],
]);

const helper = "sm/non262-strict-shell.js";
const digests = new Map(scripts).set(helper,
  "fe77ba782cbddebef6bc7f86f354f48c9b435557222ab585c6b2ee1b6c6804b6");
const gate = pinned(cases, new Map([["smStrictFrozen", {
  flags: [], modes: ["sloppy", "strict"], includes: [helper],
}]]), digests);

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smStrictFrozen") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

const rows = [{
  code: 'var o = Object.freeze({noconfig: "ow"}); delete o[p]',
  loose: false, strict: raisesType,
}];

function trace(ctx, path) {
  const targets = new Set(), freeze = ctx.Object.freeze;
  const inspect = (subject, fresh) => {
    assert.equal(Object.getPrototypeOf(subject), ctx.Object.prototype, path);
    assert.equal(Object.isExtensible(subject), fresh, path);
    assert.equal(Object.isFrozen(subject), !fresh, path);
    assert.deepEqual(Reflect.ownKeys(subject), ["noconfig"], path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(subject, "noconfig"), {
      value: "ow", writable: fresh, enumerable: true, configurable: fresh,
    }, path);
  };
  return observePredicates(ctx, path, rows, (_, tight) => {
    const n = tight ? 0 : 1;
    assert.equal(ctx.hits, n, path);
    const p = ctx.p, convert = p.toString;
    let target, count = 0;
    ctx.Object.freeze = new Proxy(freeze, {
      apply(fn, receiver, args) {
        assert.equal(receiver, ctx.Object, path);
        assert.equal(args.length, 1, path);
        assert.equal(target, undefined, path);
        target = args[0];
        assert.ok(!targets.has(target), path);
        targets.add(target);
        inspect(target, true);
        const result = Reflect.apply(fn, receiver, args);
        assert.equal(result, target, path);
        inspect(target, false);
        return result;
      },
    });
    p.toString = new Proxy(convert, {
      apply(fn, receiver, args) {
        assert.equal(receiver, p, path);
        assert.equal(args.length, 0, path);
        assert.equal(count++, 0, path);
        inspect(target, false);
        assert.equal(ctx.hits, n, path);
        const key = Reflect.apply(fn, receiver, args);
        assert.equal(key, "noconfig", path);
        assert.equal(ctx.hits, n + 1, path);
        return key;
      },
    });
    return () => {
      p.toString = convert;
      ctx.Object.freeze = freeze;
      assert.equal(count, 1, path);
      assert.equal(targets.size, n + 1, path);
      assert.equal(ctx.hits, n + 1, path);
      assert.equal(ctx.p, p, path);
      for (const o of targets) inspect(o, false);
    };
  });
}

export const smStrictFrozen = makeObserver(cases, (ctx, row, mode, spec, source) => {
  gate.requireSource(row, spec, source);
  const check = sameChecks(ctx, row.path, [[true, true], [2, 2]]);
  return result => {
    assert.equal(result, undefined, row.path);
    check();
    assert.equal(ctx.hits, 2, row.path);
    gate.trace(row, mode, spec, source, aux => trace(aux, row.path));
  };
});
