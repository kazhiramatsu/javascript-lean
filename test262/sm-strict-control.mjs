import assert from "node:assert/strict";
import { strictGate, observeCompilations } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/11.4.1.js",{"sha256":"bdc4dccf39d52dc756aeddf276875ce8df6395f3311ffe015ffbddfd52f7122f","kind":"delete","probes":6,"profile":"smStrictControl","dynamic":true}],
  ["test/staging/sm/strict/12.10.1.js",{"sha256":"f76f5c8084f54ec6fbd0124da12d7a94089a9db395139eb8711a1be4ffd66a8c","kind":"with","probes":3,"profile":"smStrictControl","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictControl");
export const { permitsEval, verifyEval } = gate;

const deletion = [
  ["delete x;", false, true],
  ["delete (x);", false, true],
  ["delete x.y;", false, false],
  ["delete Object();"],
  ["function f() { delete x; }", false, true],
  ['function f() { "use strict"; delete x; }', true, true],
];
const scoped = [
  ["with (1) {}"],
  ['function f() { "use strict"; with (1) {} }', true, true],
];
export const smStrictControl = gate.observer((ctx, {path}, spec) => {
  const sequence = spec.kind === "delete" ? deletion : scoped;
  const errors = [];
  const check = observeCompilations(ctx, path);
  const Syntax = ctx.SyntaxError;
  const has = ctx.Symbol.hasInstance;
  const original = Syntax[has];
  const strict = "'use strict'; ";
  const runs = [], completed = [];
  Object.defineProperty(Syntax, has, { configurable: true, value: new Proxy(original, {
    apply(fn, self, args) {
      const result = Reflect.apply(fn, self, args);
      errors.push({ self, args, result });
      return result;
    },
  }) });
  // Keep the direct call to %eval% inside the helper untouched.
  ctx.testLenientAndStrict = new Proxy(ctx.testLenientAndStrict, {
    apply(fn, self, [code, loose, tight]) {
      const events = [];
      function wrap(test, label) {
        return new Proxy(test, {
          apply(p, receiver, args) {
            const result = Reflect.apply(p, receiver, args);
            events.push([label, ...args, result]);
            return result;
          },
        });
      }
      const result = Reflect.apply(fn, self, [code, wrap(loose, "loose"), wrap(tight, "strict")]);
      runs.push([code, events, result]);
      return result;
    },
  });
  const O = ctx.Object;
  ctx.Object = new Proxy(O, {
    apply(fn, receiver, args) {
      const obj = Reflect.apply(fn, receiver, args);
      completed.push([args.length, obj]);
      return obj;
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(runs.length, sequence.length, path);
    const compiled = [];
    for (const [i, [code, loose, tight]] of sequence.entries()) {
      assert.deepEqual(runs[i], [code, [
        ["strict", strict + code, true], ["loose", code, true],
      ], true], path);
      if (loose !== undefined) compiled.push([strict + code, tight], [code, loose]);
    }
    if (spec.kind === "with") {
      compiled.push(['function f() { "use strict"; }; with (1) {}', false]);
      assert.equal(completed.length, 0, path);
      assert.equal(errors.length, 1, path);
      const [{ self, args, result: raised }] = errors;
      assert.equal(raised, true, path);
      assert.equal(self, Syntax, path);
      assert.equal(args.length, 1, path);
      assert.equal(Object.getPrototypeOf(args[0]), Syntax.prototype, path);
      assert.equal(args[0].constructor, Syntax, path);
    } else {
      assert.equal(errors.length, 0, path);
      assert.equal(completed.length, 2, path);
      assert.notEqual(completed[0][1], completed[1][1], path);
      for (const [argc, object] of completed) {
        assert.equal(argc, 0, path);
        assert.equal(Object.getPrototypeOf(object), O.prototype, path);
        assert.deepEqual(Reflect.ownKeys(object), [], path);
      }
    }
    check(compiled);
  };
});
