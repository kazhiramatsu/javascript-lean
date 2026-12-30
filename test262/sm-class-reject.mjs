import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/defaultConstructorNotCallable.js",{"sha256":"9655e2f3d19dfa09a50802aab3c774a8b356684310d58b23f0302ee329c46e45","kind":"class","probes":2,"profile":"smClassReject"}],
  ["test/staging/sm/class/newTargetDVG.js",{"sha256":"2a0a41abe0ab4296249eb13a3b067f3e1c3630bfe25a123b15a3aeec81a83282","kind":"target","probes":1,"profile":"smClassReject"}],
  ["test/staging/sm/class/newTargetNonFunction.js",{"sha256":"4e4c2a4ae11236e957422c463219fcc66a5b8953cf5bf176d53463c0205df6af","kind":"strings","probes":3,"profile":"smClassReject"}],
]);

export const smClassReject = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const seen = new Set(), events = [];
  const proto = ctx.Array.prototype, slot = ctx.Symbol.iterator;
  const original = proto[slot];
  if (spec.kind === "strings") {
    proto[slot] = new Proxy(original, {
      apply(fn, self, args) {
        assert.equal(args.length, 0, path);
        assert.equal(Object.getPrototypeOf(self), proto, path);
        assert.ok(ctx.Array.isArray(self), path);
        assert.equal(self.length, 0, path);
        events.push("open");
        const it = Reflect.apply(fn, self, args);
        Object.defineProperty(it, "next", {
          value: new Proxy(it.next, {
            apply(next, receiver, values) {
              assert.equal(receiver, it, path);
              assert.equal(values.length, 0, path);
              const r = Reflect.apply(next, receiver, values);
              assert.equal(r.done, true, path);
              assert.equal(r.value, undefined, path);
              events.push("end");
              return r;
            }
          })
        });
        return it;
      }
    });
  }
  const finish = observeClassThrows(ctx, path, Array(spec.probes).fill(ctx.TypeError), (fn, index) => {
    events.push(index);
    assert.equal(fn.length, 0, path);
    assert.ok(!seen.has(fn), path);
    seen.add(fn);
    if (spec.kind === "class") {
      const name = index === 0 ? "badBase" : "badSub";
      assert.equal(fn, new Script(name).runInContext(ctx, { timeout: 1000 }), path);
      assert.equal(fn.name, name, path);
      assert.equal(fn.prototype.constructor, fn, path);
      assert.equal(Object.getOwnPropertyDescriptor(fn, "prototype").writable, false, path);
      const parent = Object.getPrototypeOf(fn);
      if (index === 0) {
        assert.equal(parent, ctx.Function.prototype, path);
        assert.equal(Object.getPrototypeOf(fn.prototype), ctx.Object.prototype, path);
      } else {
        assert.notEqual(parent, ctx.Function.prototype, path);
        assert.ok(!seen.has(parent), path);
        assert.equal(Object.getPrototypeOf(parent), ctx.Function.prototype, path);
        assert.equal(Object.getPrototypeOf(fn.prototype), parent.prototype, path);
      }
    } else if (spec.kind === "target") {
      assert.equal(fn, ctx.thunk, path);
      assert.equal(Object.getPrototypeOf(fn), ctx.Function.prototype, path);
      assert.equal(Object.getOwnPropertyDescriptor(fn, "prototype").writable, true, path);
    } else {
      assert.equal(Object.getPrototypeOf(fn), ctx.Function.prototype, path);
      assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    }
  });
  const trace = { class:[0,1], target:[0], strings:[0,"open","end",1,2] };
  return result => {
    try {
      finish();
      assert.equal(result, undefined, path);
      assert.equal(seen.size, spec.probes, path);
      assert.deepEqual(events, trace[spec.kind], path);
    } finally {
      if (spec.kind === "strings") proto[slot] = original;
    }
  };
});
