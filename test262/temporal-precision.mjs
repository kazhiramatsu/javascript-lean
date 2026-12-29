import assert from "node:assert/strict";
import { Script } from "node:vm";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/(roundingincrement-undefined|roundingincrement-non-integer|roundingmode-undefined|largestunit-undefined|smallestunit-undefined|options-undefined|options-object|blank-result|basic|days-in-month|days-in-year|smallestunit-higher-units|balance-negative-time-units|round-negative-duration|roundingmode-trunc-is-default|round-relative-to-receiver|rounds-relative-to-receiver|roundingincrement-(?:hours|minutes|seconds|milliseconds|microseconds|nanoseconds))\.js$/;
const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const plain = {
  Instant:["years","months","weeks","days","hours","minutes","seconds","nanoseconds"],
  PlainDateTime:["years","months","weeks","days","nanoseconds"],
  ZonedDateTime:["years","months","weeks","days","hours","nanoseconds"],
  PlainTime:["hours","nanoseconds"],
};

export function precisionSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method,kind] = hit;
  const fixed = {
    "blank-result":1,
    "basic":family === "PlainTime" ? 4 : 0,
    "days-in-month":family === "PlainDate" && method === "since" ? 3 : 0,
    "days-in-year":family === "PlainDate" && method === "since" ? 4 : 0,
    "smallestunit-higher-units":family === "PlainDate" ? 3 : 0,
    "balance-negative-time-units":["PlainTime","PlainDateTime"].includes(family) ? 6 : 0,
    "round-negative-duration":family === "PlainDateTime" ? 1 : 0,
    "roundingmode-trunc-is-default":family === "PlainDateTime" ? 2 : 0,
    "round-relative-to-receiver":family === "PlainDateTime" && method === "since" ? 2 : 0,
    "rounds-relative-to-receiver":family === "ZonedDateTime" && method === "since" ? 2 : 0,
  };
  const stepUnit = fields.slice(4).find(u => kind === "roundingincrement-" + u);
  if (stepUnit) {
    if (family !== "PlainTime") return;
    const base = stepUnit === "hours" ? 24 : ["minutes","seconds"].includes(stepUnit) ? 60 : 1000;
    const increments = Array.from({length:base-1}, (_,i)=>i+1).filter(i=>base%i === 0);
    return { family,method,kind,helper:true,calls:increments.length,stepUnit,increments,
      profile:"temporalPrecisionHelper",features:["Temporal"] };
  }
  if (Object.hasOwn(fixed,kind)) {
    if (!fixed[kind]) return;
    const compare = kind === "smallestunit-higher-units" && method === "since";
    return { family,method,kind,helper:true,calls:fixed[kind],features:["Temporal"],
      profile:compare ? "temporalPrecisionCompare" : "temporalPrecisionHelper" };
  }
  if ((kind === "options-undefined" && family === "PlainDate") ||
      (kind === "options-object" && family === "PlainDateTime")) return;
  const helper = kind !== "options-undefined" || family === "PlainYearMonth";
  const big = !helper && (family === "Instant" || family === "ZonedDateTime");
  let calls = 3;
  if (kind === "options-object") calls = 2;
  if (kind === "roundingincrement-undefined" && family === "PlainDate") calls = 1;
  if (kind === "roundingincrement-non-integer")
    calls = family === "PlainDate" || family === "PlainDateTime" ? 2 : 1;
  if (kind === "roundingmode-undefined")
    calls = family === "PlainTime" ? 24 : family === "PlainDate" || family === "PlainYearMonth" ? 4 : 6;
  if (family === "PlainYearMonth" && (kind === "options-undefined" || kind === "largestunit-undefined"))
    calls = 6;
  return { family,method,kind,helper,calls,features:big ? ["BigInt","Temporal"] : ["Temporal"],
    profile:helper ? "temporalPrecisionHelper" : "temporalPrecision" };
}

function instrument(obj,name,apply) {
  const desc = Object.getOwnPropertyDescriptor(obj,name);
  assert.equal(typeof desc?.value,"function",name);
  Object.defineProperty(obj,name,{...desc,value:new Proxy(desc.value,{apply})});
}

// The original Script has already run in a pristine realm. Trace only
// this second copy. Forward every call with its original receiver.
export function observePrecision(row,script,ctx) {
  const { path } = row;
  const { family,method,kind,calls,helper,stepUnit,increments } = precisionSite(path);
  const owner = ctx.Temporal[family].prototype;
  const proto = ctx.Temporal.Duration.prototype;
  const results = new Set(), layouts = [], bagIds = new Set();
  let last = null, checked = 0, reads = [];
  const expectedReads = helper ? null : plain[family];
  const finish = () => {
    if (!last) return;
    if (helper) assert.equal(checked,1,path);
    else {
      assert.deepEqual(reads,expectedReads,path);
      assert.equal(checked,reads.length,path);
    }
  };
  instrument(owner,method,(target,self,args)=>{
    finish();
    assert.equal(Object.getPrototypeOf(self),owner,path);
    assert.ok(args.length === 1 || args.length === 2,path);
    assert.equal(Object.getPrototypeOf(args[0]),owner,path);
    assert.notEqual(self,args[0],path);
    const opts = args[1];
    if (opts === undefined) layouts.push(args.length === 1 ? "omitted" : "undefined");
    else {
      assert.ok(!bagIds.has(opts),path);
      bagIds.add(opts);
      if (typeof opts === "function") {
        assert.equal(Object.getPrototypeOf(opts),ctx.Function.prototype,path);
        assert.equal(opts.length,0,path);
        layouts.push("arrow");
      } else {
        assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
        layouts.push(Object.keys(opts).sort().join(","));
      }
    }
    if (stepUnit) {
      assert.equal(opts.smallestUnit,stepUnit,path);
      assert.equal(opts.roundingIncrement,increments[results.size],path);
    }
    if (kind === "blank-result") {
      assert.equal(args.length,1,path);
      assert.equal(ctx.Temporal[family].compare(self,args[0]),0,path);
    }
    last = Reflect.apply(target,self,args);
    if (kind === "blank-result") {
      assert.equal(last.blank,true,path);
      for (const f of fields) assert.equal(last[f],0,path);
    }
    assert.equal(Object.getPrototypeOf(last),proto,path);
    assert.ok(!results.has(last),path);
    results.add(last);
    reads = [];
    checked = 0;
    return last;
  });
  if (helper) {
    const helpers = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
    instrument(helpers,"assertDuration",(target,self,args)=>{
      assert.equal(self,helpers,path);
      assert.equal(args[0],last,path);
      const noMessage = ["basic","round-negative-duration","rounds-relative-to-receiver"].includes(kind);
      if (kind === "round-relative-to-receiver" && results.size === 2) {
        // The second assertion passes zero as its description and a
        // thirteenth literal which is evaluated but unused by the helper.
        assert.equal(args.length,13,path);
        assert.equal(args[11],0,path);
        assert.equal(typeof args[12],"string",path);
      } else assert.equal(args.length,noMessage ? 11 : 12,path);
      for (const [i,k] of fields.entries()) assert.equal(last[k],args[i+1],path+" "+k);
      checked++;
      return Reflect.apply(target,self,args);
    });
  } else {
    for (const key of fields) {
      const d = Object.getOwnPropertyDescriptor(proto,key);
      Object.defineProperty(proto,key,{...d,get:new Proxy(d.get,{apply(get,self,args) {
        assert.equal(self,last,path);
        assert.equal(args.length,0,path);
        reads.push(key);
        return Reflect.apply(get,self,args);
      }})});
    }
    instrument(ctx.assert,"sameValue",(target,self,args)=>{
      assert.equal(reads.length,++checked,path);
      assert.equal(args[0],args[1],path);
      return Reflect.apply(target,self,args);
    });
  }
  script.runInContext(ctx,{timeout:1000});
  finish();
  assert.equal(results.size,calls,path);
  if (kind === "options-object") assert.deepEqual(layouts,["","arrow"],path);
  if (kind === "options-undefined") {
    const times = helper ? 2 : 1;
    assert.deepEqual(layouts,["undefined","omitted","arrow"].flatMap(k=>Array(times).fill(k)),path);
  }
}
