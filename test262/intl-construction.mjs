// The original Script must have succeeded first, without instrumentation.
// In a second fresh realm prove that each TypeError came from the intended
// Intl call, not from an option getter or an absent function.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const roster = ["Collator", "NumberFormat", "DateTimeFormat",
  "PluralRules", "RelativeTimeFormat", "ListFormat"];

const attempts = new Map([
  ["DisplayNames", [[], ["en"], [["en"]]]],
  ["DurationFormat", [[], ["en"], ["not-valid-tag"]]],
  ["ListFormat", [[], ["en"], ["not-valid-tag"]]],
  ["Locale", [[], ["en"]]],
  ["PluralRules", [[], []]],
  ["RelativeTimeFormat", [[], ["en"], ["not-valid-tag"]]],
  ["Segmenter", [[], ["en"], ["not-valid-tag"]]],
]);

function record(home, family, log, restore, path) {
  const original = Object.getOwnPropertyDescriptor(home, family);
  assert.ok(original?.configurable, path);
  const ctor = original.value;
  assert.equal(typeof ctor, "function", path);
  const proxy = new Proxy(ctor, {
    apply(fn, self, args) {
      const event = { family, self, args };
      log.push(event);
      try { return Reflect.apply(fn, self, args); }
      catch (error) { event.error = error; throw error; }
    },
    construct(fn, args, target) {
      const event = { family, args, target, proxy, proto: ctor.prototype };
      log.push(event);
      const result = Reflect.construct(fn, args, target);
      event.object = result;
      return result;
    },
  });
  Object.defineProperty(home, family, { ...original, value: proxy });
  restore.push(() => {
    Object.defineProperty(home, family, original);
    assert.deepEqual(Object.getOwnPropertyDescriptor(home, family), original, path);
  });
}

function traceExtensible(ctx,script,path) {
  const family=path.split("/")[2];
  const log=[], restore=[];
  const original=Object.getOwnPropertyDescriptor(ctx.Object,"isExtensible");
  let checks=0;
  try {
    record(ctx.Intl,family,log,restore,path);
    ctx.Object.isExtensible=new Proxy(original.value,{
      apply(fn,self,args) {
        assert.equal(self,ctx.Object,path);
        assert.equal(log.length,1,path);
        const [made]=log;
        assert.equal(made.family,family,path);
        assert.equal(made.target,made.proxy,path);
        assert.equal(made.args.length,0,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],made.object,path);
        assert.equal(Object.getPrototypeOf(made.object),made.proto,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        checks++;
        return result;
      },
    });
    assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
    assert.deepEqual([log.length,checks],[1,1],path);
  } finally {
    Object.defineProperty(ctx.Object,"isExtensible",original);
    for (const undo of restore.reverse()) undo();
  }
}

export function traceIntlConstruction(ctx, script, path) {
  if (path.endsWith("/extensibility.js")) return traceExtensible(ctx,script,path);
  if (!/(?:newtarget-undefined|undefined-newtarget-throws)\.js$/.test(path)) return;
  const family = path.split("/")[2];
  const expected = attempts.get(family);
  assert.ok(expected, path);
  const helper = family === "PluralRules";
  const { Intl: home, Array: array, TypeError: type } =
    new Script("({Intl,Array,TypeError})").runInContext(ctx, { timeout: 1000 });
  const log = [], restore = [], errors = new Set(), instances = new Set();
  let next = 0;
  function call(receiver, values) {
    const e = log[next++];
    assert.equal(e.family, family, path);
    assert.equal(e.self, receiver, path);
    assert.equal(e.args.length, values.length, path);
    for (const [i, expected] of values.entries()) {
      const x = e.args[i];
      if (Array.isArray(expected)) {
        assert.ok(Array.isArray(x), path);
        assert.equal(Object.getPrototypeOf(x), array.prototype, path);
        assert.deepEqual(Reflect.ownKeys(x), ["0", "length"], path);
        assert.deepEqual(Array.from(x), expected, path);
      } else {
        assert.equal(x, expected, path);
      }
    }
    assert.ok(e.error instanceof type, path);
    assert.equal(e.error.constructor, type, path);
    assert.ok(!errors.has(e.error), path);
    errors.add(e.error);
  }
  try {
    for (const name of helper ? roster : [family]) record(home, name, log, restore, path);
    script.runInContext(ctx, { timeout: 1000 });
    for (const [i, values] of expected.entries())
      call(helper && i === 1 ? undefined : home, values);
    if (helper) {
      for (const name of roster) {
        const e = log[next++];
        assert.equal(e.family, name, path);
        assert.equal(e.target, e.proxy, path);
        assert.equal(e.args.length, 0, path);
        assert.equal(Object.getPrototypeOf(e.object), e.proto, path);
        assert.ok(Object.isExtensible(e.object), path);
        assert.ok(!instances.has(e.object), path);
        instances.add(e.object);
        call(e.object, []);
      }
    }
    assert.equal(next, log.length, path);
  } finally {
    for (const restoreOne of restore.reverse()) restoreOne();
  }
}
