// Each observer runs in a separate initialized realm after the pristine Script.
import assert from "node:assert/strict";

const names = ["Collator","NumberFormat","DateTimeFormat","PluralRules","RelativeTimeFormat","ListFormat"];

export function checkIntlArray(ctx,values,expected,path) {
  assert.ok(Array.isArray(values),path);
  assert.equal(Object.getPrototypeOf(values),ctx.Array.prototype,path);
  assert.equal(Object.isExtensible(values),true,path);
  assert.deepEqual(Reflect.ownKeys(values),[...expected.keys()].map(String).concat("length"),path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(values,"length"),
    {value:expected.length,writable:true,enumerable:false,configurable:false},path);
  for (const [i,value] of expected.entries()) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(values,String(i)),
      {value,writable:true,enumerable:true,configurable:true},path);
  }
}

export function intlServices(ctx,script,path,begin) {
  const helper = Object.getOwnPropertyDescriptor(ctx,"testWithIntlConstructors");
  assert.equal(typeof helper?.value,"function",path);
  let helpers = 0, groups = 0;
  const monitored = new Proxy(helper.value,{
    apply(run,receiver,args) {
      assert.equal(++helpers,1,path);
      assert.equal(args.length,1,path);
      const callback = new Proxy(args[0],{
        apply(body,self,actual) {
          assert.equal(actual.length,1,path);
          assert.ok(groups < names.length,path);
          const ctor = ctx.Intl[names[groups++]];
          assert.equal(actual[0],ctor,path);
          const original = Object.getOwnPropertyDescriptor(ctor,"supportedLocalesOf");
          assert.equal(typeof original?.value,"function",path);
          const hook = begin(ctor);
          const value = new Proxy(original.value,{
            apply(fn,target,xs) {
              assert.equal(target,ctor,path);
              return hook.invoke(xs,() => Reflect.apply(fn,target,xs));
            },
          });
          try {
            Object.defineProperty(ctor,"supportedLocalesOf",{...original,value});
            const result = Reflect.apply(body,self,actual);
            assert.equal(result,undefined,path);
            hook.finish();
            return result;
          } finally {
            Object.defineProperty(ctor,"supportedLocalesOf",original);
            hook.restore?.();
          }
        },
      });
      return Reflect.apply(run,receiver,[callback]);
    },
  });
  try {
    Object.defineProperty(ctx,"testWithIntlConstructors",{...helper,value:monitored});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
    assert.equal(helpers,1,path);
    assert.equal(groups,names.length,path);
  } finally {
    Object.defineProperty(ctx,"testWithIntlConstructors",helper);
  }
}

const checks = new Map([
  ["test/intl402/supportedLocalesOf-empty-and-undefined.js",["undefined","empty"]],
  ["test/intl402/supportedLocalesOf-locales-arg-coered-to-object.js",["null","empty","number","boolean"]],
  ["test/intl402/supportedLocalesOf-locales-arg-empty-array.js",["lookup","best fit"]],
  ["test/intl402/supportedLocalesOf-throws-if-element-not-string-or-object.js",Array(8).fill("element")],
]);
const elements = [undefined,null,true,false,0,5,-5,NaN];

export function traceIntlSupportedLists(ctx,script,path) {
  const required = checks.get(path);
  assert.ok(required,path);
  const distinct = new Set();
  intlServices(ctx,script,path,() => {
    let visits = 0;
    return {
      invoke(args,call) {
        const i = visits++, check = required[i];
        assert.ok(check,path);
        const options = check === "lookup" || check === "best fit";
        assert.equal(args.length,options ? 2 : 1,path);
        if (options) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),["localeMatcher"],path);
          assert.equal(args[1].localeMatcher,check,path);
        }
        const x = args[0];
        if (options || check === "empty") checkIntlArray(ctx,x,[],path);
        else if (check === "element") checkIntlArray(ctx,x,[elements[i]],path);
        else assert.equal(x,{null:null,undefined:undefined,number:5,boolean:true}[check],path);
        let result;
        try { result = call(); }
        catch (error) {
          assert.ok(check === "null" || check === "element",path);
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          assert.ok(!distinct.has(error),path);
          distinct.add(error);
          throw error;
        }
        assert.ok(check !== "null" && check !== "element",path);
        checkIntlArray(ctx,result,[],path);
        assert.notEqual(result,x,path);
        assert.ok(!distinct.has(result),path);
        distinct.add(result);
        return result;
      },
      finish() { assert.equal(visits,required.length,path); },
    };
  });
  assert.equal(distinct.size,names.length * required.length,path);
}
