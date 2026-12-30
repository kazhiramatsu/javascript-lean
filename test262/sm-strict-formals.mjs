import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/13.1.js",{"sha256":"60118006e8c4585eb727763dfb86a1111a3401f38cbd5f233ac8fc7b11c8a9e2","kind":"parameters","probes":70,"profile":"smStrictFormals","dynamic":true}],
  ["test/staging/sm/strict/regress-532254.js",{"sha256":"4bf71213259730666b37d41220206200d330adc4b789eccdc74b95a2d6cea68e","kind":"mixed","probes":1,"profile":"smStrictFormals","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictFormals");
export const { permitsEval, verifyEval } = gate;

// Pair order. O accepts both, S rejects the prefixed form, B rejects both.
// C and R use eval of a nested Function(...) which creates or rejects twice.
const outcomes = "OSSSOBBBCCRCSO" + ("SSSSBBBBSSSSBBBBSSSSSSSBBB").repeat(2) + "CRCR";

function descriptor(object, key, value, writable, configurable, path) {
  const d = Object.getOwnPropertyDescriptor(object, key);
  assert.equal(d.value, value, path);
  assert.equal(d.writable, writable, path);
  assert.equal(d.enumerable, false, path);
  assert.equal(d.configurable, configurable, path);
}

export const smStrictFormals = gate.observer((ctx, {path}, spec) => {
  const expected = spec.kind === "mixed" ? "S" : outcomes;
  assert.equal(expected.length, spec.probes, path);
  const F = ctx.Function, E = ctx.SyntaxError, base = ctx.Object.prototype;
  const events = [], fresh = new Set();
  // Never interpose on eval. Test the original strict-first helper and
  // observe its calls of Function, including calls made from direct eval.
  ctx.testLenientAndStrict = new Proxy(ctx.testLenientAndStrict, {
    apply(fn, self, args) {
      events.push({ op: "begin", args });
      const result = Reflect.apply(fn, self, args);
      events.push({ op: "end", result });
      return result;
    },
  });
  ctx.Function = new Proxy(F, {
    apply(fn, self, args) {
      try {
        const value = Reflect.apply(fn, self, args);
        events.push({ op: "normal", args: [...args], value });
        return value;
      } catch (error) {
        events.push({ op: "syntax", args: [...args], error });
        throw error;
      }
    },
  });
  for (const [target, key, op] of [
    [E.prototype, "isPrototypeOf", "prototype"],
    [E, ctx.Symbol.hasInstance, "instance"],
  ]) {
    Object.defineProperty(target, key, {
      configurable: true,
      value: new Proxy(target[key], {
        apply(fn, self, args) {
          const result = Reflect.apply(fn, self, args);
          events.push({ op, self, args, result });
          return result;
        },
      }),
    });
  }
  return result => {
    assert.equal(result, undefined, path);
    function take(op) {
      const event = events.shift();
      assert.equal(event?.op, op, path);
      return event;
    }
    for (const tag of expected) {
      const {args} = take("begin");
      assert.equal(args.length, 3, path);
      const [code] = args;
      assert.equal(typeof code, "string", path);
      const inner = tag === "C" || tag === "R";
      for (const strict of [true, false]) {
        const rejects = tag === "B" || tag === "R" || (strict && tag === "S");
        const call = take(rejects ? "syntax" : "normal");
        if (inner) {
          assert.ok(call.args.length === 2 || call.args.length === 3, path);
          assert.ok(call.args.every(x => typeof x === "string"), path);
          assert.equal("Function(" + call.args.map(x => JSON.stringify(x)).join(",") + ")", code, path);
        } else {
          assert.deepEqual(call.args, [(strict ? "'use strict'; " : "") + code], path);
        }
        if (rejects) {
          assert.equal(Object.getPrototypeOf(call.error), E.prototype, path);
          assert.equal(call.error.constructor, E, path);
          const test = take(inner ? "instance" : "prototype");
          assert.equal(test.self, inner ? E : E.prototype, path);
          assert.equal(test.args.length, 1, path);
          assert.equal(test.args[0], call.error, path);
          assert.equal(test.result, true, path);
          fresh.add(call.error);
        } else {
          const fn = call.value;
          assert.equal(typeof fn, "function", path);
          assert.equal(Object.getPrototypeOf(fn), F.prototype, path);
          descriptor(fn, "length", call.args.length - 1, false, true, path);
          descriptor(fn, "name", "anonymous", false, true, path);
          descriptor(fn, "prototype", fn.prototype, true, false, path);
          descriptor(fn.prototype, "constructor", fn, true, true, path);
          assert.equal(Object.getPrototypeOf(fn.prototype), base, path);
          fresh.add(fn);
        }
      }
      assert.equal(take("end").result, true, path);
    }
    assert.equal(events.length, 0, path);
    assert.equal(fresh.size, expected.length * 2, path);
  };
});
