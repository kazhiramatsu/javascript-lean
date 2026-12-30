import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";
import { traceRequests } from "./sm-strict-origin.mjs";

const cases = new Map([
  ["test/staging/sm/strict/8.7.2.js",{"sha256":"323d5c2306794cf998478f1e043e1dde399c376754a8d24fb25a21abdfd8368f","kind":"global","probes":8,"profile":"smStrictGlobal","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictGlobal");
export const { permitsEval, verifyEval } = gate;

const strict = "'use strict'; ";
const fields = ["undeclared_at_compiletime", "var_declared", "x", "y", "o"];

export const smStrictGlobal = gate.observer((ctx, { path }) => {
  const same = () => {
    for (const name of fields) assert.equal(name in ctx, false, path);
  };
  const before = () => {
    same();
    assert.equal("undeclared" in ctx, false, path);
  };
  const created = () => {
    same();
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx, "undeclared"),
      { value: 1, writable: true, enumerable: true, configurable: true }, path);
  };
  const variable = "var var_declared; var_declared=1";
  const compiled = "undeclared_at_compiletime=1";
  const requests = [
    { code: strict + "undeclared=1", error: "ReferenceError", before, after: before },
    { code: "undeclared=1", before, after: created },
    ...[strict, ""].map(p => ({ code: p + variable, before: created, after: created })),
    ...[strict, ""].map(p => ({
      code: p + compiled, parse: true, compile: p + compiled, before: created, after: created,
    })),
  ];
  const define = ctx.Object.defineProperty;
  const targets = new Set();
  const check = (o, writable) => {
    assert.equal(Object.getPrototypeOf(o), ctx.Object.prototype, path);
    assert.deepEqual(Reflect.ownKeys(o), ["x", "y"], path);
    for (const name of ["x", "y"]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(o, name), {
        value: 1, writable: name === "y" || writable, enumerable: true, configurable: true,
      }, path);
    }
  };
  for (const expr of ["x = 2; y = 2;", "x++;", "++x;", "x--;", "--x;"]) {
    let seen;
    requests.push({
      code: "with(obj()) { (function () { 'use strict'; " + expr + " })(); }",
      error: "TypeError",
      before() {
        created();
        assert.equal(ctx.Object.defineProperty, define, path);
        ctx.Object.defineProperty = new Proxy(define, {
          apply(fn, self, args) {
            assert.equal(self, ctx.Object, path);
            assert.equal(args.length, 3, path);
            const [o, k, d] = args;
            assert.equal(k, "x", path);
            assert.deepEqual(Reflect.ownKeys(d), ["writable"], path);
            assert.equal(d.writable, false, path);
            assert.ok(!targets.has(o), path);
            assert.equal(seen, undefined, path);
            targets.add(o);
            seen = o;
            check(o, true);
            const result = Reflect.apply(fn, self, args);
            assert.equal(result, o, path);
            check(o, false);
            return result;
          },
        });
      },
      after() {
        ctx.Object.defineProperty = define;
        check(seen, false);
        created();
      },
    });
  }
  before();
  const verify = traceRequests(ctx, path, requests);
  return value => {
    verify(value);
    assert.equal(targets.size, 5, path);
    assert.equal(ctx.Object.defineProperty, define, path);
    for (const target of targets) check(target, false);
    created();
  };
});
