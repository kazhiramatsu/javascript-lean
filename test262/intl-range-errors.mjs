// Run on a new initialized realm after the original Script has passed.
// Separate object lookup, coercion, and final error priority.
import assert from "node:assert/strict";

const date = Symbol("the Date");
const now = Symbol("the number returned by Date.now");
const poison = Symbol("throwing valueOf");
const text = Symbol("throwing toString");
const token = Symbol("shared Symbol");
const symbols = new Map([[token,"1"]]);
const lo = Symbol("Symbol(102)"), hi = Symbol("Symbol(201)");
symbols.set(lo,102);
symbols.set(hi,201);
const calendar = {
  "argument-tonumber-throws": [[poison,now],[now,poison],[text,now],[now,text],[token,now],[now,token]],
  "date-is-infinity-throws": [[Infinity,date],[-Infinity,date],[date,Infinity],[date,-Infinity],
    [Infinity,Infinity],[-Infinity,-Infinity],[Infinity,-Infinity],[-Infinity,Infinity]],
  "date-is-nan-throws": [[NaN,date],[date,NaN],[NaN,NaN]],
  "date-undefined-throws": [[],[undefined,poison],[poison,undefined],[poison],[undefined,undefined]],
};
const numeric = {
  "argument-to-Intlmathematicalvalue-throws": [[lo,201],[102,hi]],
  "nan-arguments-throws": [[NaN,23],[12,NaN],[NaN,-23],[-12,NaN],[NaN,NaN]],
  "undefined-arguments-throws": [[undefined,23],[1,undefined],[undefined,undefined]],
};
const plural = {
  "argument-tonumber-throws": [[lo,201],[102,hi]],
  "nan-arguments-throws": [[NaN,100],[100,NaN],[NaN,NaN]],
  "undefined-arguments-throws": [[undefined,201],[102,undefined],[undefined,undefined]],
};

export function traceIntlRangeErrors(ctx,script,path) {
  const [,family,name,variant] =
    /^test\/intl402\/(NumberFormat|PluralRules|DateTimeFormat)\/prototype\/(selectRange|formatRange(?:ToParts)?)\/([\w-]+)\.js$/.exec(path) ?? [];
  assert.ok(family,path);
  const dates = family === "DateTimeFormat", selects = family === "PluralRules";
  assert.equal(selects,name === "selectRange",path);
  const table = dates ? calendar : selects ? plural : numeric;
  assert.ok(Object.hasOwn(table,variant),path);
  const schedule = table[variant], current = variant === "argument-tonumber-throws";
  const ctor = ctx.Intl[family], DateCtor = ctx.Date, sym = ctx.Symbol;
  const expectedSymbols = dates ? (current ? ["1"] : []) :
    (variant.startsWith("argument-") ? [102,201] : []);
  const save = [], errors = new Set(), byDesc = new Map(), objects = new Map();
  let instance, today, reading, count = 0;
  function hook(o,k,handler,restore = save) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    assert.ok(d?.configurable && typeof d.value === "function",path);
    const replacement = new Proxy(d.value,handler);
    Object.defineProperty(o,k,{...d,value:replacement});
    restore.push(() => Object.defineProperty(o,k,d));
    return replacement;
  }
  function same(x,tag) {
    if (tag === date || tag === now) {
      const v = tag === date ? today : reading;
      assert.notEqual(v,undefined,path);
      assert.equal(x,v,path);
    } else if (tag === poison || tag === text) {
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(x),[tag === poison ? "valueOf" : "toString"],path);
      if (objects.has(tag)) assert.equal(x,objects.get(tag),path);
      else objects.set(tag,x);
    } else if (symbols.has(tag)) {
      assert.equal(typeof x,"symbol",path);
      assert.equal(x,byDesc.get(symbols.get(tag)),path);
    } else assert.equal(x,tag,path);
  }
  try {
    const symbol = hook(ctx,"Symbol",{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        const desc = expectedSymbols[byDesc.size];
        assert.notEqual(desc,undefined,path);
        assert.equal(args[0],desc,path);
        const v = Reflect.apply(fn,self,args);
        assert.equal(v.description,String(desc),path);
        assert.ok(![...byDesc.values()].includes(v),path);
        byDesc.set(desc,v);
        return v;
      },
    });
    assert.equal(symbol.toPrimitive,sym.toPrimitive,path);

    const selectedDate = hook(ctx,"Date",{
      construct(fn,args,target) {
        assert.ok(dates && !current && instance && !today,path);
        assert.equal(target,selectedDate,path);
        assert.equal(args.length,0,path);
        today = Reflect.construct(fn,args,target);
        const stamp = Reflect.apply(DateCtor.prototype.getTime,today,[]);
        assert.ok(Number.isSafeInteger(stamp) && Math.abs(stamp) <= 8640000000000000,path);
        return today;
      },
    });
    hook(DateCtor,"now",{
      apply(fn,self,args) {
        assert.ok(dates && current && reading === undefined && !instance,path);
        assert.equal(self,selectedDate,path);
        assert.equal(args.length,0,path);
        reading = Reflect.apply(fn,self,args);
        assert.ok(Number.isSafeInteger(reading) && Math.abs(reading) <= 8640000000000000,path);
        return reading;
      },
    });

    const selected = hook(ctx.Intl,family,{
      construct(fn,args,target) {
        assert.equal(instance,undefined,path);
        assert.equal(target,selected,path);
        if (current) {
          assert.equal(args.length,1,path);
          if (dates) {
            assert.notEqual(reading,undefined,path);
            assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
            assert.deepEqual(Array.from(args[0]),["pt-BR"],path);
          } else assert.equal(args[0],"en-US",path);
        } else assert.equal(args.length,0,path);
        instance = Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(instance),ctor.prototype,path);
        return instance;
      },
    });
    hook(ctor.prototype,name,{
      apply(fn,self,args) {
        assert.ok(instance,path);
        assert.equal(self,instance,path);
        const row = schedule[count++];
        assert.ok(row,path);
        assert.equal(row.length,args.length,path);
        row.forEach((tag,k) => same(args[k],tag));
        const absent = row.length < 2 || row.includes(undefined);
        const log = [], temp = [];
        const field = row.includes(text) ? text : row.includes(poison) ? poison : undefined;
        let marker;
        try {
          if (row.includes(date)) {
            for (const k of [sym.toPrimitive,"valueOf"]) hook(DateCtor.prototype,k,{
              apply(native,receiver,xs) {
                assert.equal(receiver,today,path);
                assert.deepEqual(Array.from(xs),k === sym.toPrimitive ? ["number"] : [],path);
                log.push(k);
                const value = Reflect.apply(native,receiver,xs);
                assert.equal(value,Reflect.apply(DateCtor.prototype.getTime,today,[]),path);
                return value;
              },
            },temp);
          }
          if (field) {
            const object = objects.get(field), key = field === text ? "toString" : "valueOf";
            if (field === text) hook(ctx.Object.prototype,"valueOf",{
              apply(native,receiver,xs) {
                const out = Reflect.apply(native,receiver,xs);
                if (receiver === object) {
                  assert.equal(xs.length,0,path);
                  assert.equal(out,object,path);
                  log.push("inherited");
                }
                return out;
              },
            },temp);
            hook(object,key,{
              apply(throwing,receiver,xs) {
                assert.equal(receiver,object,path);
                assert.equal(xs.length,0,path);
                log.push(key);
                try { Reflect.apply(throwing,receiver,xs); }
                catch (e) {
                  assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
                  assert.equal(e.message,"",path);
                  marker = e;
                  throw e;
                }
                assert.fail(path);
              },
            },temp);
          }
          try { Reflect.apply(fn,self,args); }
          catch (e) {
            assert.ok(!errors.has(e),path);
            errors.add(e);
            if (!absent && field) {
              assert.deepEqual(log,field === text ? ["inherited","toString"] : ["valueOf"],path);
              assert.equal(e,marker,path);
            } else {
              assert.equal(marker,undefined,path);
              assert.deepEqual(log,row.includes(date) ? [sym.toPrimitive,"valueOf"] : [],path);
              const expected = absent || row.some(t => symbols.has(t)) ? ctx.TypeError : ctx.RangeError;
              assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
            }
            throw e;
          }
          assert.fail(path);
        } finally {
          for (const restore of temp.reverse()) restore();
        }
      },
    });
    assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  } finally {
    for (const restore of save.reverse()) restore();
  }
  assert.equal(count,schedule.length,path);
  assert.equal(errors.size,count,path);
  assert.deepEqual([...byDesc.keys()],expectedSymbols,path);

  // Independent controls exercise the two priority relations even in
  // originals that never combine a bad number and a throwing operand.
  const member = ctor.prototype[name], signal = new ctx.Test262Error();
  let invoked = 0;
  const o = {valueOf() { ++invoked; throw signal; }};
  assert.throws(() => Reflect.apply(member,instance,[o,undefined]),ctx.TypeError,path);
  assert.equal(invoked,0,path);
  assert.throws(() => Reflect.apply(member,instance,[NaN,o]),e => e === signal,path);
  assert.equal(invoked,1,path);
}
