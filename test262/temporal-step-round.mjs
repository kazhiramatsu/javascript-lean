import { Script } from "node:vm";
import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const base = /^test\/built-ins\/Temporal\/(Instant|PlainTime|PlainDateTime|Duration|ZonedDateTime)\/prototype\/round\/([a-z-]+)\.js$/;
const radices = {hours:24, minutes:60, seconds:60, milliseconds:1000, microseconds:1000, nanoseconds:1000};

function count(family,kind) {
  if (kind === "roundingincrement-undefined") return 2;
  if (kind === "roundingmode-undefined" && family !== "PlainTime") return 6;
  if (kind === "roundingincrement-non-integer" && family !== "Duration") return 1;
  if (kind === "negative-epochnanoseconds" && family === "ZonedDateTime") return 1;
  if (kind === "rounding-direction" && !["PlainTime","Duration"].includes(family)) return 4;
  if (family === "PlainDateTime" && kind === "roundingmode-basic") return 6;
  if (family === "PlainDateTime" && kind === "roundingincrement-one-day") return 1;
}

export function stepRoundSite(path) {
  const hit = base.exec(path);
  if (!hit) return;
  const [,family,kind] = hit;
  const unit = kind.replace(/^roundingincrement-/,"");
  const radix = family === "PlainTime" && kind === "roundingincrement-"+unit && radices[unit];
  const increments = [];
  if (radix) for (let i=1;i<radix;i++) if (radix%i === 0) increments.push(i);
  const calls = increments.length || count(family,kind);
  if (!calls) return;
  const helper = !["Instant","ZonedDateTime"].includes(family);
  return {family,kind,calls,helper,increments,unit,features:["Temporal"],
    profile:"temporalStepRound"+(helper ? "Helper" : "")};
}

// Leave the first realm untouched. In a second realm inspect each Get
// and pair the result with the actual assertion consuming it.
export function observeStepRound({path},script,ctx) {
  const {family,kind,calls,helper,increments,unit} = stepRoundSite(path);
  const proto = ctx.Temporal[family].prototype;
  const keys = ["roundingIncrement","roundingMode","smallestUnit"];
  if (family === "Duration") keys.unshift("largestUnit","relativeTo");
  const inputs = new Set(), results = new Set();
  let receiver, previous, pending, checked = 0;
  wrap(proto,"round",(fn,self,args)=>{
    assert.equal(pending,undefined,path);
    receiver ??= self;
    assert.equal(receiver,self,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    const [options] = args;
    assert.equal(args.length,1,path);
    assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
    assert.ok(!inputs.has(options),path);
    inputs.add(options);
    if (increments.length) {
      assert.equal(options.smallestUnit,unit,path);
      assert.equal(options.roundingIncrement,increments[checked],path);
    }
    if (kind.endsWith("-undefined")) {
      const key = kind === "roundingmode-undefined" ? "roundingMode" : "roundingIncrement";
      assert.equal(options[key],undefined,path);
      assert.equal(Object.hasOwn(options,key),checked%2 === 0,path);
    }
    if (kind === "roundingincrement-non-integer") assert.equal(options.roundingIncrement,2.5,path);
    const reads = [];
    args[0] = new Proxy(options,{get(o,k,r) {
      reads.push(k);
      return Reflect.get(o,k,r);
    }});
    const result = Reflect.apply(fn,self,args);
    assert.deepEqual(reads,keys,path);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    assert.ok(result !== self && !results.has(result),path);
    results.add(result);
    if (kind.endsWith("-undefined") && checked%2) assert.equal(result.toString(),previous.toString(),path);
    previous = result;
    pending = helper ? result : result.epochNanoseconds;
    return result;
  });
  const owner = helper ? new Script("TemporalHelpers").runInContext(ctx,{timeout:1000}) : ctx.assert;
  wrap(owner,helper ? "assert"+family : "sameValue",(fn,self,args)=>{
    assert.ok(pending !== undefined,path);
    assert.equal(args[0],pending,path);
    if (!helper) assert.equal(args[1],pending,path);
    pending = undefined;
    checked++;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:1400});
  assert.equal(checked,calls,path);
  assert.equal(results.size,calls,path);
  assert.equal(pending,undefined,path);
}
