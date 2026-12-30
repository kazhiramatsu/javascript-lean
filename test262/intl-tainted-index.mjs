// Dedicated second realm. Do not infer a static method call from the filename.
import assert from "node:assert/strict";

const suffix = "supportedLocalesOf/taint-Object-prototype.js";
const cases = new Map(["Collator","NumberFormat","DateTimeFormat"].map(name =>
  ["test/intl402/" + name + "/" + suffix,name]));
cases.set("test/intl402/PluralRules/supportedLocalesOf/arguments.js","PluralRules");

export function traceIntlTaintedIndex(ctx,script,path) {
  const name = cases.get(path);
  assert.ok(name,path);
  const home = ctx.Object.prototype;
  const original = Object.getOwnPropertyDescriptor(ctx.Intl,name);
  const helper = Object.getOwnPropertyDescriptor(ctx,"taintDataProperty");
  assert.equal(typeof helper?.value,"function",path);
  assert.equal(typeof original?.value,"function",path);
  assert.equal(Object.hasOwn(home,"1"),false,path);
  let installed = false, called = false, setter, made;
  const taint = new Proxy(helper.value,{
    apply(fn,self,args) {
      assert.equal(installed,false,path);
      assert.equal(called,false,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],home,path);
      assert.equal(args[1],"1",path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,undefined,path);
      const slot = Object.getOwnPropertyDescriptor(home,"1");
      setter = slot.set;
      assert.equal(typeof setter,"function",path);
      assert.deepEqual(slot,{get:undefined,set:setter,enumerable:false,configurable:true},path);
      installed = true;
      return value;
    },
  });
  const wrapper = new Proxy(original.value,{
    construct(fn,args,newTarget) {
      assert.equal(installed,true,path);
      assert.equal(called,false,path);
      called = true;
      assert.equal(newTarget,wrapper,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],"und",path);
      assert.equal(Object.getOwnPropertyDescriptor(home,"1").set,setter,path);
      made = Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(made),fn.prototype,path);
      return made;
    },
  });
  try {
    Object.defineProperty(ctx,"taintDataProperty",{...helper,value:taint});
    Object.defineProperty(ctx.Intl,name,{...original,value:wrapper});
    const result = script.runInContext(ctx,{timeout:1500});
    assert.ok(installed && called,path);
    assert.equal(result,made,path);
    assert.equal(Object.getOwnPropertyDescriptor(home,"1").set,setter,path);
    assert.equal(Object.hasOwn(result,"1"),false,path);
  } finally {
    Reflect.deleteProperty(home,"1");
    Object.defineProperty(ctx,"taintDataProperty",helper);
    Object.defineProperty(ctx.Intl,name,original);
  }
  const result = Reflect.apply(original.value.prototype.resolvedOptions,made,[]);
  assert.equal(typeof result.locale,"string",path);
}
