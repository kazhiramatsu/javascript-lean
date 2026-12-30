// Check every constructor read in a second, unmodified-data realm.
import assert from "node:assert/strict";

export const digitReadKeys = ["localeMatcher","numberingSystem","style","currency",
  "currencyDisplay","currencySign","unit","unitDisplay","notation","minimumIntegerDigits",
  "minimumFractionDigits","maximumFractionDigits","minimumSignificantDigits",
  "maximumSignificantDigits","roundingIncrement","roundingMode","roundingPriority",
  "trailingZeroDisplay","compactDisplay","useGrouping","signDisplay"];

const fraction = "test/intl402/NumberFormat/fraction-digit-options-read-once.js";
const significant = "test/intl402/NumberFormat/significant-digits-options-get-sequence.js";
const callable = "test/intl402/NumberFormat/default-minimum-singificant-digits.js";

function observeGetters(ctx, path, args, fn) {
  const fractional = path === fraction;
  const suffix = fractional ? "FractionDigits" : "SignificantDigits";
  const names = ["minimum"+suffix, "maximum"+suffix];
  assert.equal(args.length,2,path);
  assert.equal(args[0],fractional ? "en" : "de",path);
  const bag = args[1];
  assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(bag),names,path);
  const flags = () => [ctx.minimumSignificantDigitsRead, ctx.maximumSignificantDigitsRead];
  if (!fractional) {
    assert.equal(bag,ctx.options,path);
    assert.deepEqual(flags(),[false,false],path);
  }
  for (const k of names) {
    const d = Object.getOwnPropertyDescriptor(bag,k);
    assert.equal(typeof d.get,"function",path);
    assert.deepEqual(d, {get:d.get,set:undefined,enumerable:fractional,
      configurable:fractional},path);
  }
  const reads = [], events = [];
  const input = new Proxy(bag,{
    get(o,k) {
      reads.push(k);
      const item = names.includes(k);
      if (item) {
        if (fractional) assert.deepEqual(Array.from(ctx.calls),events,path);
        else assert.deepEqual(flags(),[k === names[1],false],path);
      }
      const v = Reflect.get(o,k,o);
      assert.equal(v,item && !fractional ? 1 : undefined,path);
      if (item) {
        events.push(k);
        if (fractional) assert.deepEqual(Array.from(ctx.calls),events,path);
        else assert.deepEqual(flags(),[true,k === names[1]],path);
      }
      return v;
    },
  });
  const out = Reflect.construct(fn,[args[0],input],fn);
  assert.equal(Object.getPrototypeOf(out),fn.prototype,path);
  assert.deepEqual(reads,digitReadKeys,path);
  assert.deepEqual(events,names,path);
  return out;
}

export function traceIntlDigitReads(ctx,script,path) {
  assert.ok([fraction,significant,callable].includes(path),path);
  const source = Object.getOwnPropertyDescriptor(ctx.Intl,"NumberFormat");
  const ctor = source.value;
  const method = Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions");
  let count = 0, resolved = 0, instance;
  const value = new Proxy(ctor,{
    construct(fn,args,target) {
      assert.notEqual(path,callable,path);
      assert.equal(target,value,path);
      assert.equal(++count,1,path);
      return observeGetters(ctx,path,args,fn);
    },
    apply(fn,self,args) {
      assert.equal(path,callable,path);
      assert.equal(self,ctx.Intl,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["maximumSignificantDigits"],path);
      assert.equal(args[1].maximumSignificantDigits,count,path);
      const first = count++ === 0;
      try { instance = Reflect.apply(fn,self,args); }
      catch (error) {
        assert.equal(first,true,path);
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        throw error;
      }
      assert.equal(first,false,path);
      assert.notEqual(instance,ctx.Intl,path);
      assert.equal(Object.getPrototypeOf(instance),ctor.prototype,path);
      return instance;
    },
  });
  const read = new Proxy(method.value,{
    apply(fn,self,args) {
      assert.equal(path,callable,path);
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out.minimumSignificantDigits,1,path);
      assert.equal(out.maximumSignificantDigits,1,path);
      ++resolved;
      return out;
    },
  });
  try {
    Object.defineProperty(ctx.Intl,"NumberFormat",{...source,value});
    Object.defineProperty(ctor.prototype,"resolvedOptions",{...method,value:read});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
    assert.equal(count,path === callable ? 2 : 1,path);
    assert.equal(resolved,path === callable ? 2 : 0,path);
  } finally {
    Object.defineProperty(ctor.prototype,"resolvedOptions",method);
    Object.defineProperty(ctx.Intl,"NumberFormat",source);
  }
}
