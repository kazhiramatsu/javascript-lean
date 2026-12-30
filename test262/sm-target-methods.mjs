import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetMethods.js",{"sha256":"4966a9b141c3c15d30854d682f433b47404e81f9f5eefc7833b000386a34624c","kind":"steps","probes":2401,"profile":"smTargetMethods","count":150}],
]);


// The first literal call reaches the unmodified method. It has already
// entered when we can inspect the Script's lexical bindings. Wrap only
// subsequent calls in this independent monitoring realm.
export const smTargetMethods = makeObserver(cases, (ctx, row, mode, spec) => {
  const { path } = row;
  const observe = code => new Script(code).runInContext(ctx, {timeout:1000});
  const schedule = [], restore = [], functions = new Set();
  let first, instance, current = null, index = 0, comparisons = 0, wrapped = 0;
  function group(owner) {
    for (const kind of ["call", "get", "set"]) {
      for (let n = 0; n < spec.count; ++n) {
        schedule.push({owner, kind, values: kind === "get" ? [undefined] : [4, undefined]});
      }
    }
  }
  function trace(owner, key, kind, original, arity) {
    assert.equal(original.length, arity, path);
    assert.equal(original.name, (kind === "call" ? "" : kind+" ") + key, path);
    assert.equal(Object.getPrototypeOf(original), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(original, "prototype"), false, path);
    assert.ok(!functions.has(original), path);
    functions.add(original);
    return new Proxy(original, {
      apply(fn, receiver, args) {
        assert.equal(current, null, path);
        const event = schedule[index];
        assert.equal(owner, event.owner, path);
        assert.equal(kind, event.kind, path);
        assert.equal(args.length, arity, path);
        if (arity) assert.equal(args[0], 4, path);
        if (owner === "instance") {
          assert.equal(Object.getPrototypeOf(receiver), first.cl.prototype, path);
          if (!instance) instance = receiver;
          assert.equal(receiver, instance, path);
        } else assert.equal(receiver, owner === "literal" ? first.ol : first.cl, path);
        current = event;
        ++wrapped;
        const before = index;
        try {
          const out = Reflect.apply(fn, receiver, args);
          assert.equal(out, undefined, path);
          assert.equal(index, before + 1, path);
          return out;
        } finally {
          current = null;
        }
      }
    });
  }
  function install(owner, holder, prefix) {
    const methodKey = prefix+"Test";
    const m = Object.getOwnPropertyDescriptor(holder, methodKey);
    const a = Object.getOwnPropertyDescriptor(holder, prefix);
    for (const d of [m, a]) {
      assert.equal(d.enumerable, owner === "literal", path);
      assert.equal(d.configurable, true, path);
    }
    assert.equal(m.writable, true, path);
    Object.defineProperty(holder, methodKey, {...m,
      value:trace(owner,methodKey,"call",m.value,1)});
    Object.defineProperty(holder, prefix, {...a,
      get:trace(owner,prefix,"get",a.get,0),
      set:trace(owner,prefix,"set",a.set,1)});
    restore.push(() => {
      Object.defineProperty(holder,methodKey,m);
      Object.defineProperty(holder,prefix,a);
    });
  }
  function begin() {
    first = observe("({ol,cl,TEST_ITERATIONS})");
    assert.equal(first.TEST_ITERATIONS, spec.count, path);
    group("literal");
    group("static");
    for (let i = 0; i <= spec.count; ++i) schedule.push({kind:"new",values:[first.cl]});
    group("instance");
    install("literal",first.ol,"ol");
    install("static",first.cl,"staticcl");
    install("instance",first.cl.prototype,"cl");
  }
  let part = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      if (!first) begin();
      const event = schedule[index];
      assert.ok(event, path);
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(current, index === 0 || event.kind === "new" ? null : event, path);
      assert.equal(args[0],event.values[part],path);
      assert.equal(args[1],event.values[part],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out, undefined, path);
      ++comparisons;
      if (++part === event.values.length) { part = 0; ++index; }
      return out;
    }
  });
  return result => {
    try {
      assert.equal(result, 4, path);
      assert.equal(comparisons,spec.probes,path);
      assert.equal(index,schedule.length,path);
      assert.equal(part,0,path);
      assert.equal(functions.size,9,path);
      assert.equal(wrapped,9*spec.count-1,path);
      assert.equal(observe("clInst"),instance,path);
      assert.equal(Reflect.ownKeys(instance).length,0,path);
    } finally {
      for (const reset of restore.reverse()) reset();
    }
  };
});
