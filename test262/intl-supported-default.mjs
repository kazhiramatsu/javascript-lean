// Differential checks on the second realm. Avoid the tainted prototype
// methods while watching each resolved locale, invocation and result.
import assert from "node:assert/strict";
import { checkIntlArray, intlServices } from "./intl-supported-lists.mjs";

const kinds = new Map([
  ["test/intl402/supportedLocalesOf-duplicate-elements-removed.js","duplicates"],
  ["test/intl402/supportedLocalesOf-returned-array-elements-are-not-frozen.js","properties"],
  ["test/intl402/supportedLocalesOf-taint-Array.js","tainted"],
  ["test/intl402/supportedLocalesOf-taint-Array-2.js","matchers"],
]);

function checkPollution(ctx,old,dirty,path) {
  const proto = ctx.Array.prototype;
  const zero = Object.getOwnPropertyDescriptor(proto,"0");
  assert.equal(proto.length,dirty ? 1 : 0,path);
  if (dirty) {
    assert.equal(typeof zero?.set,"function",path);
    assert.deepEqual(zero,{set:zero.set,get:undefined,enumerable:false,configurable:true},path);
  } else assert.equal(zero,undefined,path);
  for (const [name,fn] of old) {
    const d = Object.getOwnPropertyDescriptor(proto,name);
    assert.equal(typeof d?.value,"function",path);
    assert.deepEqual(d,{value:d.value,writable:true,enumerable:false,configurable:true},path);
    if (dirty && name !== "forEach") assert.notEqual(d.value,fn,path);
    else assert.equal(d.value,fn,path);
  }
}

export function resolveLocale(ctx,ctor,path,notify) {
  const old = Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions");
  assert.equal(typeof old?.value,"function",path);
  const value = new Proxy(old.value,{
    apply(fn,receiver,args) {
      assert.equal(Object.getPrototypeOf(receiver),ctor.prototype,path);
      assert.equal(args.length,0,path);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
      const slot = Object.getOwnPropertyDescriptor(out,"locale");
      assert.equal(typeof slot?.value,"string",path);
      assert.deepEqual(slot,{value:slot.value,writable:true,enumerable:true,configurable:true},path);
      notify(slot.value);
      return out;
    },
  });
  Object.defineProperty(ctor.prototype,"resolvedOptions",{...old,value});
  return () => Object.defineProperty(ctor.prototype,"resolvedOptions",old);
}

export function traceIntlSupportedDefault(ctx,script,path) {
  const mode = kinds.get(path);
  assert.ok(mode,path);
  const dirty = mode === "tainted" || mode === "matchers";
  const expectation = mode === "matchers" ? ["lookup","best fit"] : [undefined];
  const old = new Map(["indexOf","join","push","slice","sort","forEach"]
    .map(name => [name,ctx.Array.prototype[name]]));
  const observed = new Set();
  intlServices(ctx,script,path,ctor => {
    checkPollution(ctx,old,dirty,path);
    let locale, visits = 0;
    const restore = resolveLocale(ctx,ctor,path,tag => {
      assert.equal(locale,undefined,path);
      locale = tag;
    });
    return {
      restore,
      invoke(args,call) {
        assert.equal(typeof locale,"string",path);
        assert.ok(visits < expectation.length,path);
        const matcher = expectation[visits++];
        assert.equal(args.length,matcher ? 2 : 1,path);
        if (matcher) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),["localeMatcher"],path);
          assert.equal(args[1].localeMatcher,matcher,path);
        }
        checkIntlArray(ctx,args[0],mode === "properties" ? [locale] : [locale,locale],path);
        const output = call();
        assert.notEqual(output,args[0],path);
        assert.ok(!observed.has(output),path);
        observed.add(output);
        assert.ok(output.length <= 1,path);
        checkIntlArray(ctx,output,output.length ? [ctx.Intl.getCanonicalLocales(locale)[0]] : [],path);
        locale = undefined;
        return output;
      },
      finish() {
        assert.equal(visits,expectation.length,path);
        assert.equal(locale,undefined,path);
      },
    };
  });
  checkPollution(ctx,old,dirty,path);
  assert.equal(observed.size,6 * expectation.length,path);
}
