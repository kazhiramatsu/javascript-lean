import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/10.4.2.js",{"sha256":"3b43c798ab4a44d02dd83189805bc5862618e35213f03361899d563835c11d49","kind":"origin","probes":6,"profile":"smStrictOrigin","dynamic":true}],
]);

const helper = "sm/non262-strict-shell.js";
const digests = new Map(scripts).set(helper,
  "fe77ba782cbddebef6bc7f86f354f48c9b435557222ab585c6b2ee1b6c6804b6");
const gate = pinned(cases, new Map([["smStrictOrigin", {
  flags: [], modes: ["sloppy", "strict"], includes: [helper],
}]]), digests);

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smStrictOrigin") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Additional isolated realm only. Preserve the native direct eval binding
// and leave the helper's try/catch and instanceof expressions in place.
export function traceRequests(ctx, path, requests) {
  const evalFn = ctx.eval, parent = ctx.Function, key = ctx.Symbol.hasInstance;
  const seen = new Set();
  let index = 0, active, caught, constructed, compilationFailed;
  const kinds = new Set(requests.map(x => x.error).filter(Boolean));
  for (const kind of kinds) {
    const F = ctx[kind];
    Object.defineProperty(F, key, { configurable: true, value: new Proxy(F[key], {
      apply(fn, self, args) {
        assert.equal(self, F, path);
        assert.equal(args.length, 1, path);
        assert.equal(active?.error, kind, path);
        assert.equal(caught, undefined, path);
        caught = args[0];
        assert.ok(!seen.has(caught), path);
        seen.add(caught);
        assert.equal(Object.getPrototypeOf(caught), F.prototype, path);
        assert.equal(caught.constructor, F, path);
        const ok = Reflect.apply(fn, self, args);
        assert.equal(ok, true, path);
        return ok;
      },
    }) });
  }
  ctx.Function = new Proxy(parent, {
    apply(fn, self, args) {
      assert.equal(args.length, 1, path);
      assert.equal(args[0], active?.compile, path);
      assert.equal(constructed, undefined, path);
      assert.equal(compilationFailed, undefined, path);
      try {
        constructed = Reflect.apply(fn, self, args);
        return constructed;
      } catch (e) {
        compilationFailed = e;
        throw e;
      }
    },
  });
  const wrap = (fn, name, ctor) => new Proxy(fn, {
    apply(f, self, args) {
      assert.equal(active, undefined, path);
      active = requests[index++];
      assert.ok(active, path);
      assert.equal(name, active.error ? "raisesException" :
        active.parse ? "parsesSuccessfully" : "completesNormally", path);
      assert.equal(ctor, active.error ? ctx[active.error] : undefined, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], active.code, path);
      active.before?.();
      const ok = Reflect.apply(f, self, args);
      assert.equal(ok, true, path);
      assert.equal(caught !== undefined, Boolean(active.error), path);
      if (active.compile !== undefined && !active.error) {
        assert.equal(typeof constructed, "function", path);
        assert.equal(constructed.length, 0, path);
        assert.equal(Object.getPrototypeOf(constructed), parent.prototype, path);
        assert.ok(!seen.has(constructed), path);
        seen.add(constructed);
      } else assert.equal(constructed, undefined, path);
      assert.equal(compilationFailed, active.compile === undefined ? undefined : caught, path);
      active.after?.();
      active = caught = constructed = compilationFailed = undefined;
      return ok;
    },
  });
  ctx.completesNormally = wrap(ctx.completesNormally, "completesNormally");
  ctx.parsesSuccessfully = wrap(ctx.parsesSuccessfully, "parsesSuccessfully");
  ctx.raisesException = new Proxy(ctx.raisesException, {
    apply(fn, self, args) {
      assert.equal(args.length, 1, path);
      return wrap(Reflect.apply(fn,self,args), "raisesException", args[0]);
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(index, requests.length, path);
    assert.equal(active, undefined, path);
    assert.equal(ctx.eval, evalFn, path);
  };
}

const direct = "eval('010')";
const directive = "eval('\"use strict\"; 010')";
const alias = "var evil=eval; evil('010')";
const requests = [
  { code: "'use strict'; " + direct, error: "SyntaxError" },
  { code: direct },
  { code: "'use strict'; " + directive, error: "SyntaxError" },
  { code: directive, error: "SyntaxError" },
  { code: "'use strict'; " + alias },
  { code: alias },
  { code: "Function('010')", compile: "010" },
  { code: "Function('\"use strict\"; 010')", compile: '"use strict"; 010', error: "SyntaxError" },
];

function receiver(ctx, path, mode) {
  const proto = ctx.Boolean.prototype, unwrap = proto.valueOf;
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assert.equal(args[0], args[1], path);
      if (++seen <= 5) assert.equal(args[0], true, path);
      else {
        assert.equal(seen, 6, path);
        assert.equal(args[0], ctx.call_this, path);
        assert.equal(args[1], ctx.eval_this, path);
        if (mode === "strict") assert.equal(args[0], true, path);
        else {
          assert.equal(typeof args[0], "object", path);
          assert.equal(Object.getPrototypeOf(args[0]), proto, path);
          assert.equal(Reflect.apply(unwrap, args[0], []), true, path);
        }
      }
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      return result;
    },
  });
  return () => {
    assert.equal(seen, 6, path);
    assert.equal("evil" in ctx, false, path);
  };
}

export const smStrictOrigin = makeObserver(cases, (ctx, row, mode, spec, source) => {
  gate.requireSource(row, spec, source);
  const check = receiver(ctx, row.path, mode);
  return result => {
    assert.equal(result, undefined, row.path);
    check();
    gate.trace(row, mode, spec, source, aux => {
      const final = receiver(aux, row.path, mode);
      const trace = traceRequests(aux, row.path, requests);
      return value => { trace(value); final(); };
    });
  };
});
