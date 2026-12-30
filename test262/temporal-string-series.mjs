import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map();
for (const family of ["Instant","ZonedDateTime"]) {
  const zoned = family === "ZonedDateTime";
  const stem = family.toLowerCase() + "-string";
  for (const op of ["from","compare","equals","since","until"]) {
    const compare = op === "compare", from = op === "from";
    const span = ["since","until"].includes(op);
    const part = from || compare ? op : "prototype/" + op;
    const put = (file, length, abrupt, helpers = span) => {
      const scale = compare ? 2 : 1;
      const profile = "temporalStringSeries" + (helpers ? "Helper" : "");
      cases.set("test/built-ins/Temporal/" + family + "/" + part + "/" + file + ".js",
        {family, op, zoned, from, compare, span, profile, features:["Temporal"],
          calls:scale * length, errors:scale * abrupt});
    };
    put(stem, zoned && !from ? 7 : 9, zoned ? (from ? 5 : 4) : 2);
    put(stem + "-multiple-offsets", zoned ? 2 : 1, zoned ? 1 : 0);
    if (zoned) put("argument-string-sub-minute-offset", 5, 5, false);
    else put(stem + "-sub-minute-offset", compare ? 1 : 41, compare ? 0 : 40);
  }
}
export const stringSeriesSite = path => cases.get(path);

const billion = 1000000000n;
function clock(part) {
  const [,h,m,s = "0",frac = ""] = /^(\d\d):(\d\d)(?::(\d\d)(?:\.(\d{1,9}))?)?$/.exec(part);
  return (BigInt(h)*3600n + BigInt(m)*60n + BigInt(s))*billion + BigInt(frac.padEnd(9,"0"));
}
function offset(part) {
  return part === "Z" ? 0n : clock(part.slice(1)) * (part[0] === "-" ? -1n : 1n);
}

// The accepted positive inputs all use the epoch date. A sub-minute
// identifier fails even when its seconds and fractional part are zero.
function coordinate(input, zoned, ignore) {
  if (/\[[+-](?:\d{6}|\d\d:\d\d:\d\d)(?:\.\d{1,9})?\]$/.test(input)) return null;
  const [,time,off,zone] =
    /^1970-01-01T([\d:.]+)(Z|[+-][\d:.]+)?(?:\[(UTC|Etc\/Ignored|[+-]\d\d:\d\d)\])?(?:\[u-ca=hebrew\])?$/.exec(input);
  const t = clock(time);
  if (!zoned) return off ? [t - offset(off)] : null;
  if (!zone) return null;
  const shift = zone === "UTC" ? 0n : offset(zone);
  if (!ignore && off && off !== "Z" && offset(off) !== shift) return null;
  return [t - (off === "Z" && !ignore ? 0n : shift),zone];
}

const units = ["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
function balanced(total,zoned) {
  const magnitude = total < 0n ? -total : total;
  const fields = [0,0,0,0,0,0,0,0,0,0];
  let left = magnitude;
  for (let i = zoned ? 4 : 6; i < units.length; ++i) {
    const scale = [3600n*billion,60n*billion,billion,1000000n,1000n,1n][i-4];
    const n = left / scale;
    fields[i] = Number(total < 0n ? -n : n);
    left %= scale;
  }
  return fields;
}

const realm = new Script("({T:Temporal,A:assert,O:Object,R:RangeError,H:typeof TemporalHelpers==='undefined'?undefined:TemporalHelpers})");
export function observeStringSeries({path},script,ctx) {
  const {family,op,zoned,from,compare,span,profile,calls,errors} = cases.get(path);
  const {T,A,O,R,H} = realm.runInContext(ctx,{timeout:1000});
  const ctor = T[family], owner = from || compare ? ctor : ctor.prototype;
  const peers = new Map(), thrown = new Set(), values = new Set(), opts = new Set();
  const point = obj => {
    assert.equal(Object.getPrototypeOf(obj),ctor.prototype,path);
    return zoned ? [obj.epochNanoseconds,obj.timeZoneId] : [obj.epochNanoseconds];
  };
  let n = 0, catching = false, fault, pair, pending, completed = 0;
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    assert.ok(n < calls && pending === undefined && !fault,path);
    const index = n++;
    const explicit = from && args.length === 2;
    if (from || compare) assert.equal(self,ctor,path);
    assert.equal(args.length,compare || explicit ? 2 : 1,path);
    const slot = compare ? index % 2 : 0;
    const input = args[slot];
    assert.equal(typeof input,"string",path);
    const obj = compare ? args[1-slot] : self;
    const base = from ? null : point(obj);
    if (!from) {
      if (peers.has(obj)) assert.deepEqual(base,peers.get(obj),path);
      else peers.set(obj,base);
      if (!compare) assert.equal(peers.size,1,path);
    }
    if (compare) {
      if (slot === 0) pair = {input,obj};
      else {
        assert.equal(pair.input,input,path);
        assert.equal(pair.obj,obj,path);
        pair = undefined;
      }
    }
    const log = [];
    let ignore = false;
    if (explicit) {
      const options = args[1];
      assert.equal(zoned,true,path);
      assert.equal(Object.getPrototypeOf(options),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(options),["offset"],path);
      assert.ok(!opts.has(options),path);
      const value = ["reject","ignore"][opts.size];
      assert.ok(value,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(options,"offset"),
        {value,writable:true,enumerable:true,configurable:true},path);
      opts.add(options);
      ignore = value === "ignore";
      args[1] = new Proxy(options,{get(o,key,receiver) {
        log.push(key);
        return Reflect.get(o,key,receiver);
      }});
    }
    const read = () => assert.deepEqual(log,explicit ? ["disambiguation","offset","overflow"] : [],path);
    const expected = coordinate(input,zoned,ignore);
    assert.equal(catching,expected === null,path);
    if (expected === null) {
      try {
        Reflect.apply(fn,self,args);
      } catch (e) {
        read();
        assert.equal(Object.getPrototypeOf(e),R.prototype,path);
        assert.equal(e.constructor,R,path);
        assert.ok(!thrown.has(e),path);
        thrown.add(e);
        fault = e;
        throw e;
      }
      assert.fail(path);
    }
    const result = Reflect.apply(fn,self,args);
    read();
    if (from || span) {
      assert.ok(!values.has(result) && !peers.has(result),path);
      values.add(result);
    }
    if (from) assert.deepEqual(point(result),expected,path);
    if (op === "equals") assert.equal(result,
      base[0] === expected[0] && (!zoned || base[1] === expected[1]),path);
    if (compare) {
      const delta = slot ? base[0] - expected[0] : expected[0] - base[0];
      assert.equal(result,delta < 0n ? -1 : delta > 0n ? 1 : 0,path);
    }
    if (span) {
      assert.equal(Object.getPrototypeOf(result),T.Duration.prototype,path);
      const delta = op === "since" ? base[0] - expected[0] : expected[0] - base[0];
      const fields = balanced(delta,zoned);
      assert.deepEqual(units.map(k=>result[k]),fields,path);
      pending = {result,fields};
    }
    return result;
  }});
  A.throws = new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(catching,false,path);
    assert.equal(self,A,path);
    assert.equal(args[0],R,path);
    assert.equal(typeof args[1],"function",path);
    catching = true;
    const value = Reflect.apply(fn,self,args);
    assert.ok(fault,path);
    catching = false;
    fault = undefined;
    return value;
  }});
  if (profile === "temporalStringSeriesHelper") {
    H.assertDuration = new Proxy(H.assertDuration,{apply(fn,self,args) {
      assert.equal(self,H,path);
      assert.equal(args[0],pending.result,path);
      // Proxy trap arguments can have the tested realm's Array prototype.
      assert.deepEqual(Array.from(args).slice(1,11),pending.fields,path);
      pending = undefined;
      ++completed;
      return Reflect.apply(fn,self,args);
    }});
  }
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([n,thrown.size,catching,fault,pair,pending],
    [calls,errors,false,undefined,undefined,undefined],path);
  assert.equal(values.size,from || span ? calls-errors : 0,path);
  assert.equal(completed,span ? calls-errors : 0,path);
  assert.equal(opts.size,zoned && from && calls === 9 ? 2 : 0,path);
  for (const [obj,original] of peers) assert.deepEqual(point(obj),original,path);
}
