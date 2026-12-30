// Use after a pristine execution. On the observation pass only, intercept
// the inherited data read and then forward the unbound call unchanged.
import assert from "node:assert/strict";

export function traceIntlUnboundMethods(ctx,script,path) {
  const [,family,name,variant] =
    /^test\/intl402\/(\w+)\/prototype\/(\w+)\/([\w-]+)\.js$/.exec(path) ?? [];
  const date = family === "DateTimeFormat", duration = family === "DurationFormat";
  const methods = {
    DateTimeFormat:["formatRange","formatRangeToParts"],
    DurationFormat:["format","formatToParts","resolvedOptions"],
    NumberFormat:["formatRange","formatRangeToParts"],
    PluralRules:["selectRange"],
  };
  assert.ok(Object.hasOwn(methods,family) && methods[family].includes(name),path);
  assert.equal(variant,date ? "this-bad-object" :
    duration ? "throw-invoked-as-func" : "invoked-as-func",path);

  const service = ctx.Intl[family], holder = service.prototype;
  const original = Object.getOwnPropertyDescriptor(holder,name);
  const errors = new Set();
  let receiver, count = 0, reads = 0;
  const observed = new Proxy(original.value,{
    apply(method,self,args) {
      assert.equal(reads,1,path);
      assert.equal(typeof method,"function",path);
      if (date) {
        assert.equal(args.length,0,path);
        if (count === 0) {
          assert.equal(Object.getPrototypeOf(self),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(self),[],path);
        } else if (count === 1) {
          assert.equal(self,receiver,path);
          assert.ok(Number.isSafeInteger(ctx.Date.prototype.getTime.call(self)),path);
        } else if (count === 2) assert.equal(self,service,path);
        else assert.equal(self,holder,path);
      } else {
        assert.equal(self,undefined,path);
        if (duration) {
          if (name === "resolvedOptions") assert.equal(args.length,0,path);
          else {
            assert.equal(args.length,1,path);
            const bag = args[0];
            assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
            assert.deepEqual(Reflect.ownKeys(bag),["hours","minutes","seconds"],path);
            assert.deepEqual({...bag},{hours:1,minutes:46,seconds:40},path);
          }
        } else assert.deepEqual(Array.from(args),[1,23],path);
      }
      count++;
      try { Reflect.apply(method,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        errors.add(e);
        throw e;
      }
      assert.fail("expected TypeError for detached method");
    },
  });
  const scope = date ? ctx : ctx.Intl, binding = date ? "Date" : family;
  const descriptor = Object.getOwnPropertyDescriptor(scope,binding);
  const ctor = new Proxy(descriptor.value,{
    construct(fn,args,target) {
      assert.equal(target,ctor,path);
      assert.equal(receiver,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(count,date ? 1 : 0,path);
      receiver = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(receiver),fn.prototype,path);
      if (!date) assert.ok(!Object.hasOwn(receiver,name),path);
      return receiver;
    },
  });
  try {
    Object.defineProperty(scope,binding,{...descriptor,value:ctor});
    Object.defineProperty(holder,name,{configurable:true,get() {
      assert.equal(this,date ? holder : receiver,path);
      reads++;
      return observed;
    }});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    Object.defineProperty(holder,name,original);
    Object.defineProperty(scope,binding,descriptor);
  }
  assert.ok(receiver,path);
  assert.equal(reads,1,path);
  assert.equal(count,date ? 4 : 1,path);
  assert.equal(errors.size,count,path);
  if (!date) {
    const args = duration ? (name === "resolvedOptions" ? [] : [{hours:1}]) : [1,23];
    assert.doesNotThrow(() => Reflect.apply(original.value,receiver,args),path);
  }
}
