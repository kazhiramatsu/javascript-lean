// Second realm only. Observe both source forEach loops at the native boundary.
import assert from "node:assert/strict";
import {intlServices,checkIntlArray} from "./intl-supported-lists.mjs";
import {resolveLocale} from "./intl-supported-default.mjs";

const custom = Symbol("custom");
const inputs = [undefined,"lookup","best fit",custom,null,0,5,NaN,true,false,"invalid"];

function observeMethod(ctx,object,call,path) {
  assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(object),["toString"],path);
  const slot = Object.getOwnPropertyDescriptor(object,"toString");
  assert.equal(typeof slot?.value,"function",path);
  let conversions = 0;
  const value = new Proxy(slot.value,{
    apply(fn,self,args) {
      assert.equal(self,object,path);
      assert.equal(args.length,0,path);
      assert.equal(++conversions,1,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,"lookup",path);
      return out;
    },
  });
  Object.defineProperty(object,"toString",{...slot,value});
  try {
    const result = call();
    assert.equal(conversions,1,path);
    return result;
  } finally {
    Object.defineProperty(object,"toString",slot);
  }
}

export function traceIntlSupportedOptions(ctx,script,path) {
  assert.equal(path,"test/intl402/supportedLocalesOf-test-option-localeMatcher.js");
  const fresh = new Set();
  const remember = x => {
    assert.equal(fresh.has(x),false,path);
    fresh.add(x);
  };
  intlServices(ctx,script,path,ctor => {
    let locale, visits = 0;
    const restore = resolveLocale(ctx,ctor,path,tag => {
      assert.equal(locale,undefined,path);
      locale = tag;
    });
    return {
      restore,
      invoke(args,call) {
        assert.equal(typeof locale,"string",path);
        assert.ok(visits < inputs.length,path);
        const index = visits++;
        const expected = inputs[index];
        assert.equal(args.length,2,path);
        const [request,options] = args;
        checkIntlArray(ctx,request,[locale],path);
        remember(request);
        assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
        remember(options);
        assert.deepEqual(Reflect.ownKeys(options),["localeMatcher"],path);
        const slot = Object.getOwnPropertyDescriptor(options,"localeMatcher");
        assert.ok(slot && "value" in slot && slot.writable && slot.configurable && slot.enumerable,path);
        if (expected !== custom) assert.ok(Object.is(slot.value,expected),path);
        if (index >= 4) {
          try { call(); } catch (error) {
            assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
            remember(error);
            throw error;
          }
          assert.fail("Expected localeMatcher rejection for " + path);
        }
        const result = expected === custom ? observeMethod(ctx,slot.value,call,path) : call();
        checkIntlArray(ctx,result,result.length ? [ctx.Intl.getCanonicalLocales(locale)[0]] : [],path);
        remember(result);
        return result;
      },
      finish() { assert.equal(visits,inputs.length,path); },
    };
  });
}
