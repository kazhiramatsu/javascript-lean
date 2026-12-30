import assert from "node:assert/strict";
import { Script } from "node:vm";

const folder = "test/intl402/DisplayNames/locales-";
const files = ["length-poison-throws.js","length-tolength-throws.js","symbol-length.js"];

// Only in the second realm. The symbol and BigInt length checks can
// also fail later at the missing-options gate. The independent control
// below supplies valid options so that stage cannot mask the result.
export function traceIntlLocaleLength(ctx,script,path) {
  const kind = files.indexOf(path.slice(folder.length));
  assert.ok(path.startsWith(folder) && kind !== -1,path);
  const ctor = Object.getOwnPropertyDescriptor(ctx.Intl,"DisplayNames");
  const define = Object.getOwnPropertyDescriptor(ctx.Object,"defineProperty");
  const local = ctx.Symbol.prototype;
  const steps = [];
  const errors = [];
  let attempts = 0, receiver, box, symbol, marker, actual;
  function throws(fn,self,args) {
    try {
      Reflect.apply(fn,self,args);
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
      assert.equal(e.message,"",path);
      assert.equal(marker,undefined,path);
      marker = e;
      throw e;
    }
    assert.fail(path);
  }
  const descriptors = new Proxy(define.value,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      const [target,key,attrs] = args;
      if (kind === 2) {
        assert.equal(target,local,path);
        if (key === "length") assert.deepEqual(Object.getOwnPropertyDescriptor(local,key),
          {value:1,writable:true,enumerable:true,configurable:true},path);
        else {
          assert.equal(key,"0",path);
          assert.equal(Object.hasOwn(local,key),false,path);
        }
      } else {
        assert.equal(kind,0,path);
        assert.equal(key,"length",path);
        receiver = target;
      }
      assert.deepEqual(Reflect.ownKeys(attrs),["get"],path);
      steps.push("define:" + key);
      attrs.get = new Proxy(attrs.get,{
        apply(get,obj,xs) {
          assert.equal(xs.length,0,path);
          steps.push("get:" + key);
          if (kind === 0) {
            assert.equal(obj,receiver,path);
            return throws(get,obj,xs);
          }
          if (box === undefined) box = obj;
          assert.equal(obj,box,path);
          assert.equal(Object.getPrototypeOf(obj),local,path);
          assert.equal(Reflect.apply(local.valueOf,obj,[]),symbol,path);
          const value = Reflect.apply(get,obj,xs);
          assert.equal(value,key === "length" ? 1 : "en",path);
          return value;
        },
      });
      const defined = Reflect.apply(fn,self,args);
      assert.equal(defined,target,path);
      const kept = kind === 2 && key === "length";
      assert.deepEqual(Object.getOwnPropertyDescriptor(target,key),
        {get:attrs.get,set:undefined,enumerable:kept,configurable:kept},path);
      return defined;
    },
  });

  function observeLength(locales,n,invoke) {
    const field = Object.getOwnPropertyDescriptor(locales,"length");
    assert.equal(field.configurable,true,path);
    assert.equal(field.writable,true,path);
    const item = field.value;
    const key = ["valueOf",Symbol.toPrimitive,"toString"][n];
    const method = key && Object.getOwnPropertyDescriptor(item,key);
    const parent = ctx.Object.prototype;
    const inherited = Object.getOwnPropertyDescriptor(parent,"valueOf");
    try {
      Object.defineProperty(locales,"length",{
        configurable:true,enumerable:field.enumerable,
        get() {
          assert.equal(this,locales,path);
          steps.push("read");
          return item;
        },
      });
      if (!key) {
        if (n === 3) assert.equal(typeof item,"symbol",path);
        else {
          assert.equal(n,4,path);
          assert.equal(item,1n,path);
        }
      } else {
        assert.deepEqual(Reflect.ownKeys(item),[key],path);
        if (n === 2) Object.defineProperty(parent,"valueOf",{...inherited,
          value:new Proxy(inherited.value,{
            apply(fn,self,args) {
              if (self === item) {
                assert.equal(args.length,0,path);
                steps.push("inherited");
              }
              return Reflect.apply(fn,self,args);
            },
          }),
        });
        Object.defineProperty(item,key,{...method,value:new Proxy(method.value,{
          apply(fn,self,args) {
            assert.equal(self,item,path);
            assert.deepEqual(Array.from(args),n === 1 ? ["number"] : [],path);
            steps.push(key);
            return throws(fn,self,args);
          },
        })});
      }
      return invoke();
    } finally {
      if (n === 2) Object.defineProperty(parent,"valueOf",inherited);
      if (method) Object.defineProperty(item,key,method);
      Object.defineProperty(locales,"length",field);
    }
  }

  const selected = new Proxy(ctor.value,{
    construct(fn,args,newTarget) {
      const n = attempts++;
      marker = undefined;
      steps.push("construct");
      const invoke = () => Reflect.construct(fn,args,newTarget);
      if (kind === 2) {
        assert.equal(args.length,2,path);
        [symbol] = args;
        assert.equal(typeof symbol,"symbol",path);
        assert.equal(args[1].type,"language",path);
        actual = invoke();
        return actual;
      }
      assert.equal(args.length,1,path);
      if (!receiver) receiver = args[0];
      assert.equal(receiver,args[0],path);
      try {
        if (kind === 0) invoke();
        else observeLength(receiver,n,invoke);
      } catch (e) {
        if (n < 3) {
          assert.ok(marker,path);
          assert.equal(e,marker,path);
          steps.push("marker");
        } else {
          assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
          assert.equal(marker,undefined,path);
          steps.push("typeError");
        }
        assert.equal(errors.includes(e),false,path);
        errors.push(e);
        throw e;
      }
      assert.fail(path);
    },
  });
  try {
    if (kind !== 1) Object.defineProperty(ctx.Object,"defineProperty",{...define,value:descriptors});
    Object.defineProperty(ctx.Intl,"DisplayNames",{...ctor,value:selected});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    Object.defineProperty(ctx.Intl,"DisplayNames",ctor);
    if (kind !== 1) Object.defineProperty(ctx.Object,"defineProperty",define);
  }
  if (kind === 0) {
    assert.deepEqual(steps,["define:length","construct","get:length","marker"],path);
  } else if (kind === 1) {
    assert.deepEqual(steps,[
      "construct","read","valueOf","marker",
      "construct","read",Symbol.toPrimitive,"marker",
      "construct","read","inherited","toString","marker",
      "construct","read","typeError","construct","read","typeError",
    ],path);
    assert.equal(errors.length,5,path);
    for (const length of [Symbol(),1n]) {
      assert.throws(() => new ctor.value({length},{type:"language"}),ctx.TypeError,path);
    }
    assert.throws(() => new ctor.value({length:0}),ctx.TypeError,path);
    assert.doesNotThrow(() => new ctor.value({length:0},{type:"language"}),path);
  } else {
    assert.deepEqual(steps,["define:length","define:0","construct","get:length","get:0"],path);
    const actualCalls = new Script("calls").runInContext(ctx,{timeout:500});
    assert.deepEqual(Array.from(actualCalls),["length","0"],path);
    assert.equal(Object.getPrototypeOf(actual),ctor.value.prototype,path);
    assert.equal(Reflect.apply(ctor.value.prototype.resolvedOptions,actual,[]).type,"language",path);
  }
}
