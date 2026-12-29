import assert from "node:assert/strict";
import { Script } from "node:vm";
import { monthCode, validateYear, verifyDate } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/with\/(leap-months|leap-year|constrain-day)-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
export function isDay(path) {
  const m = path.match(pattern);
  return !!m && !(m[2] === "constrain-day" && ["indian","islamic-umalqura"].includes(m[3]));
}

// Resolve the calendar code against the requested year before computing
// the day limit. Both error paths are observable in the unmodified file.
function resolve(calendar, fields, ym, path) {
  const { year, monthCode:requested } = fields;
  const plan = validateYear(calendar, year);
  const codes = plan.widths.map((_, i) => monthCode(plan, i + 1));
  let code = requested;
  if (!codes.includes(code)) {
    assert.match(code, /^M(?:0[1-9]|1[0-2])L$/, path);
    if (calendar === "hebrew") {
      assert.equal(code, "M05L", path);
      code = "M06";
    } else {
      assert.ok(["chinese", "dangi"].includes(calendar), path);
      code = code.slice(0,-1);
    }
  }
  const index = codes.indexOf(code);
  assert.ok(index >= 0, path);
  const day = ym ? 1 : fields.day;
  assert.ok(Number.isSafeInteger(day) && day > 0, path);
  const last = plan.widths[index];
  return {
    overflow: requested !== code || day > last,
    values: [year, index+1, code, ym ? undefined : Math.min(day,last)],
  };
}

const read = (context, name) => new Script(name).runInContext(context, { timeout:1000 });

// In a second fresh realm compare the object identities, argument lists,
// constructor brand, error classes and the order of helper observations.
export function observeDay(row, source, script, original, ctx) {
  const path = row.path;
  const [,family,,calendar] = path.match(pattern);
  const ym = family === "PlainYearMonth", zoned = family === "ZonedDateTime";
  const C = ctx.Temporal[family], P = C.prototype;
  const initials = new Map(), results = [], projected = [], checked = [], all = new Set();
  const argsSeen = new Set(), errors = new Set();
  const helpers = read(ctx, "TemporalHelpers");
  const view = zoned ? "PlainDateTime" : family;
  const options = [], argsCount = [];
  const record = (value,expected) => {
    assert.equal(Object.getPrototypeOf(value),P,path);
    assert.ok(!all.has(value),path);
    all.add(value);
    assert.deepEqual([value.year,value.month,value.monthCode,value.day],expected.values,path);
    verifyDate(value,family,calendar,path);
  };
  const argumentsOf = args => {
    assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
    assert.ok(!argsSeen.has(args[0]),path);
    argsSeen.add(args[0]);
    if (args.length === 2) {
      assert.deepEqual(Object.keys(args[1]),["overflow"],path);
      assert.equal(args[1].overflow,"reject",path);
      options.push(args[1]);
    } else assert.equal(args.length,1,path);
    return args[0];
  };
  C.from = new Proxy(C.from, {
    apply(fn,self,args) {
      assert.equal(self,C,path);
      assert.equal(args.length,2,path);
      const bag = argumentsOf(args);
      assert.equal(bag.calendar,calendar,path);
      const expected = resolve(calendar,bag,ym,path);
      assert.equal(expected.overflow,false,path);
      const receiver = Reflect.apply(fn,self,args);
      record(receiver,expected);
      initials.set(receiver,String(receiver));
      return receiver;
    },
  });
  P.with = new Proxy(P.with, {
    apply(fn,self,args) {
      assert.ok(initials.has(self),path);
      assert.equal(String(self),initials.get(self),path);
      const bag = argumentsOf(args);
      const keys = Object.keys(bag);
      assert.equal(keys.length,1,path);
      assert.ok(["year","monthCode","day"].includes(keys[0]),path);
      const expected = resolve(calendar,{year:self.year,monthCode:self.monthCode,day:self.day,...bag},ym,path);
      const throws = expected.overflow && args.length === 2;
      argsCount.push(args.length);
      let value;
      try {
        value = Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(throws,true,path);
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        assert.equal(error.constructor,ctx.RangeError,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        throw error;
      }
      assert.equal(throws,false,path);
      record(value,expected);
      results.push(value);
      return value;
    },
  });
  if (zoned) P.toPlainDateTime = new Proxy(P.toPlainDateTime, {
    apply(fn,self,args) {
      assert.equal(self,results[projected.length],path);
      assert.equal(args.length,0,path);
      const plain = Reflect.apply(fn,self,args);
      verifyDate(plain,"PlainDateTime",calendar,path);
      projected.push(plain);
      return plain;
    },
  });
  const key = "assert"+view;
  helpers[key] = new Proxy(helpers[key], {
    apply(fn,self,args) {
      assert.equal(args[0],(zoned ? projected : results)[checked.length],path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Temporal[view].prototype,path);
      checked.push(args[0]);
      return Reflect.apply(fn,self,args);
    },
  });
  script.runInContext(ctx,{timeout:1500});
  assert.ok(errors.size > 0 && results.length > 0,path);
  assert.equal(checked.length,results.length,path);
  assert.equal(projected.length,zoned ? results.length : 0,path);
  assert.equal(argsCount.length,errors.size+results.length,path);
  assert.equal(argsCount.length,source.match(/\.with\s*\(/g).length,path);
  assert.ok(argsCount.includes(1) && argsCount.includes(2),path);
  assert.equal(read(ctx,"calendar"),calendar,path);
  assert.equal(read(original,"calendar"),calendar,path);
  const policy = read(ctx,"options");
  for (const obj of options) assert.equal(obj,policy,path);
  const names = [...source.matchAll(/\bconst\s+([a-zA-Z_$][\w$]*)\s*=\s*Temporal\./g)].map(m => m[1]);
  assert.equal(names.length,initials.size,path);
  for (const [i,[value,text]] of [...initials].entries()) {
    assert.equal(String(value),text,path);
    assert.equal(read(ctx,names[i]),value,path);
    assert.equal(String(read(original,names[i])),text,path);
  }
}
