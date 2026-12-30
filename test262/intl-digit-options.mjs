// Observe call order, numeric limits and the actual exception class.
// The unmodified Script runs first. Install only in a new clean realm.
import assert from "node:assert/strict";

const before = ["localeMatcher","numberingSystem","style","currency","currencyDisplay",
  "currencySign","unit","unitDisplay","notation","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","roundingIncrement"];
const interpreted = [...before,"roundingMode","roundingPriority","trailingZeroDisplay"];
const complete = [...interpreted,"compactDisplay","useGrouping","signDisplay"];
const tag = "test/intl402/NumberFormat/";

function plan(path) {
  const file = path.slice(tag.length);
  assert.ok(path.startsWith(tag),path);
  if (file === "constructor-roundingIncrement-invalid.js") {
    const roundingIncrement = 2;
    return {locale:[], entries:[
      ...[0,3,4,5000.1,5001].map(n => [{roundingIncrement:n},before,"RangeError"]),
      ...["morePrecision","lessPrecision"].map(roundingPriority =>
        [{roundingIncrement,roundingPriority},interpreted,"TypeError"]),
      [{roundingIncrement,minimumSignificantDigits:1},interpreted,"TypeError"],
      [{roundingIncrement,maximumFractionDigits:3,minimumFractionDigits:2},interpreted,"RangeError"],
    ]};
  }
  if (file === "dft-currency-mnfd-range-check-mxfd.js") {
    return {locale:"en", entries:[["USD",1],["CLF",3]].map(([currency,maximumFractionDigits]) =>
      [{style:"currency",currency,maximumFractionDigits},complete])};
  }
  const [,name,direction] =
    /^throws-for-((?:maximum|minimum)FractionDigits)-(over|under)-limit\.js$/.exec(file);
  const over = direction === "over";
  return {locale:undefined, entries:[
    [{[name]:over ? 100 : 0},complete],
    [{[name]:over ? 101 : -1},interpreted,"RangeError"],
  ]};
}

export function traceIntlDigitOptions(ctx,script,path) {
  const {locale,entries} = plan(path);
  const source = Object.getOwnPropertyDescriptor(ctx.Intl,"NumberFormat");
  const ctor = source.value;
  const resolve = Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions");
  const records = new Map();
  const failures = new Set(), seen = new Set();
  let index = 0;
  const value = new Proxy(ctor, {
    apply() { assert.fail(path); },
    construct(fn, args, target) {
      assert.equal(target,value,path);
      const [opts,keys,kind] = entries[index++];
      assert.equal(args.length,2,path);
      if (Array.isArray(locale)) {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
        assert.equal(args[0].length,0,path);
      } else assert.equal(args[0],locale,path);
      const o = args[1];
      assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
      assert.ok(!seen.has(o),path);
      seen.add(o);
      assert.deepEqual(Reflect.ownKeys(o),Object.keys(opts),path);
      for (const [k,v] of Object.entries(opts)) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
          {value:v,writable:true,enumerable:true,configurable:true},path);
      }
      const log = [];
      const input = new Proxy(o,{
        get(obj,k,self) {
          log.push(k);
          return Reflect.get(obj,k,self);
        },
      });
      let result;
      try {
        result = Reflect.construct(fn,[args[0],input],fn);
      } catch (error) {
        assert.ok(kind,path);
        assert.equal(Object.getPrototypeOf(error),ctx[kind].prototype,path);
        assert.ok(!failures.has(error),path);
        failures.add(error);
        throw error;
      } finally {
        assert.deepEqual(log,keys,path);
      }
      assert.equal(kind,undefined,path);
      assert.equal(Object.getPrototypeOf(result),ctor.prototype,path);
      const actual = Reflect.apply(resolve.value,result,[]);
      for (const [k,v] of Object.entries(opts)) assert.equal(actual[k],v,path);
      assert.ok(actual.minimumFractionDigits <= actual.maximumFractionDigits,path);
      if (opts.currency) records.set(result,opts.maximumFractionDigits);
      return result;
    },
  });
  const method = new Proxy(resolve.value,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.ok(records.has(self),path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out.maximumFractionDigits,records.get(self),path);
      records.delete(self);
      return out;
    },
  });
  try {
    Object.defineProperty(ctx.Intl,"NumberFormat",{...source,value});
    Object.defineProperty(ctor.prototype,"resolvedOptions",{...resolve,value:method});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
    assert.equal(index,entries.length,path);
    assert.equal(records.size,0,path);
    assert.equal(failures.size,entries.filter(row => row[2]).length,path);
  } finally {
    Object.defineProperty(ctor.prototype,"resolvedOptions",resolve);
    Object.defineProperty(ctx.Intl,"NumberFormat",source);
  }
}
