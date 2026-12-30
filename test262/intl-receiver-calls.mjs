// Observe a second fresh Script realm only after the ordinary run.
// Check the identity of every receiver passed to the actual method,
// argument evaluation, and where the native TypeError originates.
import assert from "node:assert/strict";

const record = Symbol("ordinary object"), array = Symbol("empty array");
const date = Symbol("Date"), foreign = Symbol("initialized DateTimeFormat");
const token = Symbol("Symbol()");
function plan(ctx,family,member,variant) {
  const ctor = ctx.Intl[family], proto = ctor.prototype;
  const getter = family === "Collator" ? "compare" : "format";
  const s = family.toLowerCase(), nested = [undefined,null,true,0,family,array,record];
  const entries = (name,list) => list.map(x => [name,x]);
  const out = (attempts,symbols=[],dates=[],other=false) => ({attempts,symbols,dates,other});
  if (!member && ["DateTimeFormat","Collator","NumberFormat"].includes(family) &&
      variant === "this-value-"+s+"-prototype") return out([[getter,proto]]);
  if (!member && ["DateTimeFormat","Collator"].includes(family) &&
      variant === "this-value-not-"+s)
    return out([...entries(getter,nested),...entries("resolvedOptions",nested)]);
  if (family === "NumberFormat" && variant === "this-value-not-numberformat" &&
      ["format","resolvedOptions","formatToParts"].includes(member))
    return out(entries(member,[...nested,token]),[[]]);
  if (family === "DisplayNames" && member === "resolvedOptions") {
    if (variant === "this-not-object-throws")
      return out(entries(member,[undefined,"en",1,null,true,false,token]),[[]]);
    if (variant === "this-object-lacks-internal-throws")
      return out(entries(member,[proto,record,ctor,ctx.Intl,foreign]),[],[],true);
  }
  if (family === "DateTimeFormat") {
    if (member === "formatToParts" && variant === "this-has-not-internal-throws")
      return out(entries(member,[record,date]),[],[[]]);
    if (variant === "this-is-not-object-throws" &&
        ["formatToParts","formatRange","formatRangeToParts"].includes(member)) {
      const range = member !== "formatToParts";
      return out(entries(member,[undefined,null,42,"foo",false,true,token]),
        [[range ? "3" : "1"]],range ? [["1997-08-22T00:00"],["1999-06-26T00:00"]] : []);
    }
  }
  assert.fail("unsupported Intl receiver schedule");
}

export function traceIntlReceiverCalls(ctx,script,path) {
  const [,family,member,variant] =
    /^test\/intl402\/(\w+)\/prototype\/(?:(\w+)\/)?([\w-]+)\.js$/.exec(path) ?? [];
  assert.ok(family,path);
  const {attempts,symbols,dates,other} = plan(ctx,family,member,variant);
  const proto = ctx.Intl[family].prototype;
  const save = [], refs = new Map(), errors = new Set(), inputs = [], values = [];
  let count = 0, reads = 0, instance;
  function hook(o,k,handler) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    assert.ok(d?.configurable,path);
    const slot = d.get ? "get" : "value";
    assert.equal(typeof d[slot],"function",path);
    const proxy = new Proxy(d[slot],handler);
    Object.defineProperty(o,k,{...d,[slot]:proxy});
    save.push(() => Object.defineProperty(o,k,d));
    return proxy;
  }
  function receiver(self,x) {
    switch (x) {
      case record:
      case array:
        assert.equal(Object.getPrototypeOf(self),x === record ? ctx.Object.prototype : ctx.Array.prototype,path);
        assert.equal(Array.isArray(self),x === array,path);
        assert.deepEqual(Reflect.ownKeys(self),x === record ? [] : ["length"],path);
        if (x === array) assert.equal(self.length,0,path);
        if (refs.has(x)) assert.equal(self,refs.get(x),path);
        refs.set(x,self);
        break;
      case date:
        assert.equal(inputs.length,1,path);
        assert.equal(self,inputs[0],path);
        break;
      case foreign:
        assert.ok(instance,path);
        assert.equal(self,instance,path);
        assert.equal(typeof Reflect.apply(ctx.Intl.DateTimeFormat.prototype.resolvedOptions,self,[]).locale,
          "string",path);
        break;
      case token:
        assert.equal(values.length,1,path);
        assert.equal(self,values[0],path);
        break;
      default: assert.equal(self,x,path);
    }
  }
  try {
    if (other) {
      const ctor = hook(ctx.Intl,"DateTimeFormat",{
        construct(fn,args,target) {
          assert.equal(target,ctor,path);
          assert.equal(args.length,0,path);
          assert.equal(instance,undefined,path);
          assert.equal(count,4,path);
          return instance = Reflect.construct(fn,args,target);
        },
      });
    }
    if (symbols.length) hook(ctx,"Symbol",{
      apply(fn,self,args) {
        assert.equal(self,undefined,path);
        assert.deepEqual(Array.from(args),symbols[values.length],path);
        const sym = Reflect.apply(fn,self,args);
        values.push(sym);
        return sym;
      },
    });
    if (dates.length) {
      const ctor = hook(ctx,"Date",{
        construct(fn,args,target) {
          assert.equal(target,ctor,path);
          assert.deepEqual(Array.from(args),dates[inputs.length],path);
          const value = Reflect.construct(fn,args,target);
          assert.ok(!inputs.includes(value),path);
          inputs.push(value);
          return value;
        },
      });
      hook(ctx.Date.prototype,Symbol.toPrimitive,{
        apply(fn,self,args) {
          if (inputs.includes(self)) ++reads;
          return Reflect.apply(fn,self,args);
        },
      });
    }
    for (const name of new Set(attempts.map(([n]) => n))) {
      hook(proto,name,{
        apply(fn,self,args) {
          const [expected,x] = attempts[count++] ?? [];
          assert.equal(name,expected,path);
          receiver(self,x);
          const argsWanted = name.startsWith("formatRange") ? 2 : 0;
          assert.equal(args.length,argsWanted,path);
          if (argsWanted) {
            assert.equal(inputs.length,2,path);
            assert.equal(args[0],inputs[0],path);
            assert.equal(args[1],inputs[1],path);
          }
          try { Reflect.apply(fn,self,args); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
            errors.add(e);
            throw e;
          }
          assert.fail("initialized-receiver check did not reject");
        },
      });
    }
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    for (const restore of save.reverse()) restore();
  }
  assert.equal(values.length,symbols.length,path);
  assert.equal(inputs.length,dates.length,path);
  assert.equal(reads,0,path);
  assert.equal(count,attempts.length,path);
  assert.equal(errors.size,count,path);
  assert.equal(instance !== undefined,other,path);
}
