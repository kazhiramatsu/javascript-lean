import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/round-cross-unit-boundary\.js$/;

export function carrySite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  return { family,method,profile:"temporalCarry",features:["Temporal"] };
}

export function observeCarry({path},script,ctx) {
  const {family,method} = carrySite(path);
  const helper = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const ctor = ctx.Temporal[family], names = pluralUnits("PlainDateTime");
  const seen = new Set(), units = [], expected = ["largestUnit","roundingIncrement","roundingMode","smallestUnit"];
  let pending;
  function fresh(x,proto) {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  wrap(ctor.prototype,method,(target,self,args)=>{
    assert.equal(args.length,2,path);
    assert.equal(pending,undefined,path);
    const [other,options] = args;
    fresh(self,ctor.prototype);
    fresh(other,ctor.prototype);
    fresh(options,ctx.Object.prototype);
    assert.equal(ctor.compare(self,other),-1,path);
    const keys = ["largestUnit","smallestUnit"];
    if (family === "PlainYearMonth") {
      keys.push("roundingIncrement");
      assert.equal(options.roundingIncrement,3,path);
    }
    keys.push("roundingMode");
    assert.deepEqual(Reflect.ownKeys(options),keys,path);
    assert.equal(options.roundingMode,"expand",path);
    const reads = [];
    const proxy = new Proxy(options,{get(o,k,r) {
      reads.push(k);
      return Reflect.get(o,k,r);
    }});
    pending = Reflect.apply(target,self,[other,proxy]);
    fresh(pending,ctx.Temporal.Duration.prototype);
    assert.deepEqual(reads,expected,path);
    assert.equal(pending.sign,method === "since" ? -1 : 1,path);
    const nonzero = names.filter(k=>pending[k] !== 0);
    assert.deepEqual(nonzero,[options.largestUnit],path);
    units.push(options.smallestUnit);
    return pending;
  });
  wrap(helper,"assertDuration",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(args[0],pending,path);
    assert.equal(args.length,12,path);
    for (const [i,k] of names.entries()) assert.equal(pending[k],args[i+1],path);
    pending = undefined;
    return Reflect.apply(target,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(pending,undefined,path);
  const sequence = family === "Instant" || family === "PlainTime" ? ["minutes"] :
    family === "PlainDate" || family === "PlainYearMonth" ? ["months"] :
    ["months","minutes","microseconds"];
  assert.deepEqual(units,sequence,path);
}
