import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const helper = "sm/non262-strict-shell.js";
const digests = new Map(scripts).set(helper,
  "fe77ba782cbddebef6bc7f86f354f48c9b435557222ab585c6b2ee1b6c6804b6");

export function strictGate(cases, profile) {
  const gate = pinned(cases, new Map([[profile, {
    flags: [], modes: ["sloppy", "strict"], includes: [helper],
  }]]), digests);
  return {
    permitsEval: (row, p) => row.features?.length === 0 && gate.permitsEval(row, p),
    verifyEval(row, p, harness) {
      if (p !== profile) return false;
      assert.deepEqual(row.features, [], row.path);
      return gate.verifyEval(row, p, harness);
    },
    observer(install) {
      return makeObserver(cases, (ctx, row, mode, spec, source) => {
        gate.requireSource(row, spec, source);
        const checked = sameChecks(ctx, row.path,
          Array.from({ length: spec.probes }, () => [true, true]));
        return result => {
          assert.equal(result, undefined, row.path);
          checked();
          gate.trace(row, mode, spec, source, aux => install(aux, row, spec));
        };
      });
    },
  };
}

// Only an extra context receives these observers. Exceptions cross the
// original helper's catch, which checks isPrototypeOf on the same object.
export function observeCompilations(ctx, path) {
  const F = ctx.Function, E = ctx.SyntaxError;
  const proto = E.prototype;
  const inherits = proto.isPrototypeOf;
  const events = [];
  ctx.Function = new Proxy(F, {
    apply(fn, receiver, args) {
      try {
        const value = Reflect.apply(fn, receiver, args);
        events.push({ op: "created", args, value });
        return value;
      } catch (error) {
        events.push({ op: "syntax", args, error });
        throw error;
      }
    },
  });
  Object.defineProperty(proto, "isPrototypeOf", {
    configurable: true,
    value: new Proxy(inherits, {
      apply(fn, receiver, args) {
        const result = Reflect.apply(fn, receiver, args);
        events.push({ op: "caught", args, receiver, result });
        return result;
      },
    }),
  });
  return expected => {
    const unique = new Set();
    const count = expected.length;
    for (const [text, invalid] of expected) {
      const item = events.shift();
      assert.equal(item?.op, invalid ? "syntax" : "created", path);
      assert.equal(item.args.length, 1, path);
      assert.equal(item.args[0], text, path);
      if (invalid) {
        assert.equal(Object.getPrototypeOf(item.error), proto, path);
        assert.equal(item.error.constructor, E, path);
        const test = events.shift();
        assert.equal(test?.op, "caught", path);
        assert.equal(test.receiver, proto, path);
        assert.equal(test.args.length, 1, path);
        assert.equal(test.args[0], item.error, path);
        assert.equal(test.result, true, path);
        unique.add(item.error);
      } else {
        assert.equal(typeof item.value, "function", path);
        assert.equal(item.value.length, 0, path);
        assert.equal(Object.getPrototypeOf(item.value), F.prototype, path);
        unique.add(item.value);
      }
    }
    assert.equal(unique.size, count, path);
    assert.equal(events.length, 0, path);
  };
}

const cases = new Map([
  ["test/staging/sm/strict/11.13.1.js",{"sha256":"b27c7dfa6332ca4b615bde9bc1a858b3518222228f3f686056cd1963bfc8c5a3","kind":"assign","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/11.13.2.js",{"sha256":"6d9a856ef2a18abcea66dbeff6932f2b34ca172f0c85563856672dae9c6356c2","kind":"plusAssign","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/11.3.1.js",{"sha256":"7525ae99d1895d58aa63ad4998939d52893bf4092d1f2b1039bb93498bd0605a","kind":"postInc","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/11.3.2.js",{"sha256":"7a87f6ba4fe8f655191c2d81060086868f60e1ba0a309c480767db1b8a05c429","kind":"postDec","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/11.4.4.js",{"sha256":"7d4aa22f3ea905dcb5f0a21bf00716e4cf4fd8b6a1fd8d296f4d5f13bda7e262","kind":"preInc","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/11.4.5.js",{"sha256":"e73d1551dc5e2b3a716044e7f09c055ec342053c707a8abd71effa0ac92c137f","kind":"preDec","probes":4,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/12.14.1.js",{"sha256":"cb8b7c0e15214a3b6f022f32ec9e2dc0a9e35ffef5ff0562ff6a69c5476b8ecf","kind":"catch","probes":6,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/12.2.1-01.js",{"sha256":"df6f86109d7a5d49f736b7197400923dec24a163f1a55aa1a2e056a291d9c438","kind":"lexical","probes":14,"profile":"smStrictSyntax","dynamic":true}],
  ["test/staging/sm/strict/12.2.1.js",{"sha256":"126fc65ae2531233140eb1f1b2f766a36e072aa4d567e8989743e58b1da36e27","kind":"variable","probes":4,"profile":"smStrictSyntax","dynamic":true}],
]);

function targets(kind) {
  const ids = ["eval", "arguments"];
  const bindings = ids.flatMap(x => [x, "[" + x + "]", "{x:" + x + "}"]);
  function declarations(name) {
    const init = name === "const" ? " = undefined" : "";
    return ids.flatMap(x => ["", "x" + init + ","].map(pre =>
      name + " " + pre + x + init + ";"));
  }
  if (kind === "catch") return bindings.map(x => "try{}catch(" + x + "){}");
  if (kind === "lexical") return [
    ...declarations("let"), ...declarations("const"),
    ...bindings.map(x => "for (let " + x + " in [])break;"),
  ];
  if (kind === "variable") return declarations("var");
  const [left, right] = {
    assign: ["", "=1"], plusAssign: ["", "+=1"],
    postInc: ["", "++"], postDec: ["", "--"],
    preInc: ["++", ""], preDec: ["--", ""],
  }[kind];
  return ["arguments", "eval", "(arguments)", "(eval)"].map(x => left + x + right);
}

const gate = strictGate(cases, "smStrictSyntax");
export const { permitsEval, verifyEval } = gate;
export const smStrictSyntax = gate.observer((ctx, {path}, spec) => {
  const verify = observeCompilations(ctx, path);
  const codes = targets(spec.kind);
  assert.equal(codes.length, spec.probes, path);
  const sequence = codes.flatMap(code => [["'use strict'; " + code, true], [code, false]]);
  return result => {
    assert.equal(result, undefined, path);
    verify(sequence);
  };
});
