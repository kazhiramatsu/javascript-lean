// Observe the unmodified service constructor in an independent realm.
// The regular run has already seen the original, unwrapped options.
import assert from "node:assert/strict";

const units = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const resolve = ["localeMatcher","numberingSystem"];
const order = {
  DateTimeFormat:["localeMatcher","calendar","numberingSystem","hour12","hourCycle","timeZone",
    "weekday","era","year","month","day","dayPeriod","hour","minute","second",
    "fractionalSecondDigits","timeZoneName","formatMatcher","dateStyle","timeStyle"],
  DurationFormat:[...resolve,"style",...units.flatMap(key => [key,key+"Display"]),"fractionalDigits"],
  NumberFormat:[...resolve,"style","currency","currencyDisplay","currencySign","unit","unitDisplay",
    "notation","minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
    "minimumSignificantDigits","maximumSignificantDigits","roundingIncrement","roundingMode",
    "roundingPriority","trailingZeroDisplay"],
  RelativeTimeFormat:[...resolve,"style","numeric"],
};
const malformed = ["","a","ab","abcdefghi","abc-abcdefghi","!invalid!"];
const style = ["","FULL"," long","short ","narrow","numeric"];
const values = {
  calendar:[...malformed,"-gregory-","gregory-","gregory--","gregory-nu","gregory-nu-",
    "gregory-nu-latn","gregoryé","gregory역법"],
  numberingSystem:[...malformed,"-latn-","latn-","latn--","latn-ca","latn-ca-",
    "latn-ca-gregory","latné","latn编号"],
  dateStyle:style,
  timeStyle:style,
  dayPeriod:["","LONG"," long","short ","full","numeric"],
  timeZoneName:["","short "," long","offset","generic"],
  fractionalSecondDigits:["LONG"," long","short ","full","numeric",-1,4,"4","-1",-0.00001,3.000001],
  fractionalDigits:[-10,10],
  trailingZeroDisplay:["","Auto","StripIfInteger","stripifinteger"," auto","auto "],
};

export function traceIntlInvalidOptions(ctx,script,path) {
  const [,family,key] =
    /^test\/intl402\/(\w+)\/(?:constructor\/constructor\/options-|constructor-(?:options-)?)(\w+)-invalid\.js$/.exec(path) ?? [];
  assert.ok(Object.hasOwn(order,family) && Object.hasOwn(values,key),path);
  const index = order[family].indexOf(key);
  assert.ok(index >= 0,path);
  const prior = order[family].slice(0,index+1);
  const errors = new Set(), bags = new Set();
  const original = Object.getOwnPropertyDescriptor(ctx.Intl,family);
  let count = 0;
  const selected = new Proxy(original.value,{
    construct(ctor,args,target) {
      const value = values[key][count++];
      assert.equal(target,selected,path);
      assert.equal(args.length,2,path);
      if (key === "trailingZeroDisplay") {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.ok(Array.isArray(args[0]) && !args[0].length,path);
      } else assert.equal(args[0],"en",path);
      const o = args[1];
      assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
      bags.add(o);
      assert.deepEqual(Reflect.ownKeys(o),[key],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(o,key),
        {value,writable:true,enumerable:true,configurable:true},path);
      const visited = [];
      const observe = new Proxy(Object.create(null),{
        get(_,name,self) {
          assert.equal(self,observe,path);
          visited.push(name);
          return Reflect.get(o,name,o);
        },
      });
      try { Reflect.construct(ctor,[args[0],observe],target); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.deepEqual(visited,prior,path);
        errors.add(e);
        throw e;
      }
      assert.fail("expected rejection of "+family+"."+key);
    },
  });
  try {
    Object.defineProperty(ctx.Intl,family,{...original,value:selected});
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    Object.defineProperty(ctx.Intl,family,original);
  }
  assert.equal(count,values[key].length,path);
  assert.equal(errors.size,count,path);
  assert.equal(bags.size,count,path);
}
