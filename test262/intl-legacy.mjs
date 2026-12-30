// Dedicated initialized realm for optional-mode-independent checks.
import assert from "node:assert/strict";

const pattern = /^test\/intl402\/(DateTimeFormat|NumberFormat)\/(?:constructor-|prototype\/(format|resolvedOptions)\/)no-instanceof\.js$/;

export function traceIntlLegacy(ctx,script,path) {
  const [,name,method] = path.match(pattern) ?? [];
  assert.ok(name,path);
  const ctor = ctx.Intl[name], base = ctor.prototype;
  const has = ctx.Symbol.hasInstance;
  const define = Object.getOwnPropertyDescriptor(ctx.Object,"defineProperty");
  const create = Object.getOwnPropertyDescriptor(ctx.Object,"create");
  const member = method && Object.getOwnPropertyDescriptor(base,method);
  let poisoned = 0, got = 0, calls = 0, invoked, error, receiver;
  assert.equal(Object.hasOwn(ctor,has),false,path);
  const touch = new Proxy(define.value,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      assert.equal(++poisoned,1,path);
      assert.equal(args[0],ctor,path);
      assert.equal(args[1],has,path);
      const attr = args[2];
      assert.deepEqual(Reflect.ownKeys(attr),["get"],path);
      assert.equal(typeof attr.get,"function",path);
      attr.get = new Proxy(attr.get,{
        apply(get,target,xs) {
          got++;
          assert.equal(target,ctor,path);
          assert.equal(xs.length,0,path);
          return Reflect.apply(get,target,xs);
        },
      });
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,ctor,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctor,has),
        {get:attr.get,set:undefined,configurable:false,enumerable:false},path);
      return result;
    },
  });
  const make = new Proxy(create.value,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],base,path);
      assert.equal(receiver,undefined,path);
      assert.equal(poisoned,0,path);
      receiver = Reflect.apply(fn,self,args);
      return receiver;
    },
  });
  try {
    Object.defineProperty(ctx.Object,"defineProperty",{...define,value:touch});
    Object.defineProperty(ctx.Object,"create",{...create,value:make});
    if (method) {
      const field = method === "format" ? "get" : "value";
      const value = new Proxy(member[field],{
        apply(fn,self,args) {
          assert.equal(poisoned,1,path);
          assert.equal(++calls,1,path);
          assert.equal(self,receiver,path);
          assert.equal(args.length,0,path);
          invoked = true;
          try { return Reflect.apply(fn,self,args); } catch (e) {
            error = e;
            throw e;
          }
        },
      });
      Object.defineProperty(base,method,{...member,[field]:value});
    }
    const result = script.runInContext(ctx,{timeout:1500});
    assert.equal(poisoned,1,path);
    assert.equal(got,0,path);
    if (method) {
      assert.equal(invoked,true,path);
      assert.equal(Object.getPrototypeOf(receiver),base,path);
      assert.deepEqual(Reflect.ownKeys(receiver),[],path);
      assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
      assert.equal(result,undefined,path);
    } else {
      assert.equal(receiver,undefined,path);
      assert.equal(Object.getPrototypeOf(result),base,path);
      assert.equal(typeof Reflect.apply(base.resolvedOptions,result,[]).locale,"string",path);
    }
    // The getter remains live. Check the counterfactual after application.
    assert.throws(() => Reflect.get(ctor,has),e => Object.getPrototypeOf(e) === ctx.Test262Error.prototype);
    assert.equal(got,1,path);
  } finally {
    Object.defineProperty(ctx.Object,"create",create);
    Object.defineProperty(ctx.Object,"defineProperty",define);
    if (method) Object.defineProperty(base,method,member);
  }
}
