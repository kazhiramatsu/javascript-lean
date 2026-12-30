// Called on a fresh second realm after the ordinary run.
import assert from "node:assert/strict";

export function traceIntlDateErrors(ctx,script,path) {
  const [,method,variant] =
    /^test\/intl402\/DateTimeFormat\/prototype\/(format|formatToParts)\/([\w-]+)\.js$/.exec(path) ?? [];
  const bound = method === "format";
  const valueOf = Symbol("valueOf"), text = Symbol("toString"), token = Symbol("symbol");
  const schedule = {
    "throws-value-non-finite":[NaN,Infinity,-Infinity],
    "date-is-infinity-throws":[Infinity,-Infinity],
    "date-is-nan-throws":[NaN,"lol"],
    "return-abrupt-tonumber-date":[valueOf,text,token],
  };
  assert.ok(Object.hasOwn(schedule,variant),path);
  assert.equal(bound,variant === "throws-value-non-finite",path);
  const expected = schedule[variant], save = [], errors = new Set();
  let service, cached, symbol, gets = 0, calls = 0;
  function replace(o,k,slot,handler,restore=save) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    const proxy = new Proxy(d[slot],handler);
    Object.defineProperty(o,k,{...d,[slot]:proxy});
    restore.push(() => Object.defineProperty(o,k,d));
    return proxy;
  }
  const monitor = {
    apply(fn,self,args) {
      assert.equal(self,service,path);
      assert.equal(args.length,1,path);
      const x = args[0], want = expected[calls++], temp = [], steps = [];
      let thrown;
      try {
        if (want === token) {
          assert.equal(typeof x,"symbol",path);
          assert.equal(x,symbol,path);
        } else if (want === valueOf || want === text) {
          const key = want === valueOf ? "valueOf" : "toString";
          assert.deepEqual(Reflect.ownKeys(x),[key],path);
          assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
          if (want === text) replace(ctx.Object.prototype,"valueOf","value",{
            apply(f,receiver,xs) {
              const result = Reflect.apply(f,receiver,xs);
              if (receiver === x) {
                assert.equal(xs.length,0,path);
                assert.equal(result,x,path);
                steps.push("inherited");
              }
              return result;
            },
          },temp);
          replace(x,key,"value",{
            apply(f,receiver,xs) {
              assert.equal(receiver,x,path);
              assert.equal(xs.length,0,path);
              steps.push(key);
              try { Reflect.apply(f,receiver,xs); }
              catch (e) {
                assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
                thrown = e;
                throw e;
              }
              assert.fail("expected user conversion to throw");
            },
          },temp);
        } else assert.equal(x,want,path);
        try { Reflect.apply(fn,self,args); }
        catch (e) {
          if (want === valueOf || want === text) {
            assert.equal(e,thrown,path);
            assert.deepEqual(steps,want === text ? ["inherited","toString"] : ["valueOf"],path);
          } else {
            const type = want === token ? ctx.TypeError : ctx.RangeError;
            assert.equal(Object.getPrototypeOf(e),type.prototype,path);
          }
          errors.add(e);
          throw e;
        }
        assert.fail("date conversion unexpectedly returned");
      } finally {
        for (const restore of temp.reverse()) restore();
      }
    },
  };
  try {
    const ctor = replace(ctx.Intl,"DateTimeFormat","value",{
      construct(fn,args,target) {
        assert.equal(target,ctor,path);
        assert.equal(service,undefined,path);
        assert.equal(args.length,bound ? 0 : 1,path);
        if (!bound) {
          assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
          assert.deepEqual(Array.from(args[0]),["pt-BR"],path);
        }
        return service = Reflect.construct(fn,args,target);
      },
    });
    if (expected.includes(token)) replace(ctx,"Symbol","value",{
      apply(fn,self,args) {
        assert.equal(self,undefined,path);
        assert.deepEqual(Array.from(args),["1"],path);
        assert.equal(symbol,undefined,path);
        assert.equal(calls,2,path);
        return symbol = Reflect.apply(fn,self,args);
      },
    });
    if (bound) {
      let forward;
      replace(ctor.prototype,method,"get",{
        apply(fn,self,args) {
          assert.equal(self,service,path);
          assert.equal(args.length,0,path);
          const original = Reflect.apply(fn,self,args);
          if (gets++ === 0) {
            cached = original;
            forward = new Proxy(original,monitor);
          }
          assert.equal(cached,original,path);
          return forward;
        },
      });
    } else replace(ctor.prototype,method,"value",monitor);
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    for (const restore of save.reverse()) restore();
  }
  assert.ok(service,path);
  assert.equal(calls,expected.length,path);
  assert.equal(errors.size,calls,path);
  assert.equal(gets,bound ? calls : 0,path);
}
