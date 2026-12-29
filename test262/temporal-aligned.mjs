import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/exact-multiple-of-larger-unit\.js$/;

export function alignedSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  return { family,method,profile:"temporalAligned",features:["Temporal"] };
}

export function observeAligned({path},script,ctx) {
  const {family,method} = alignedSite(path);
  const helper = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const ctor = ctx.Temporal[family], names = pluralUnits("PlainDateTime");
  const seen = new Set(), units = [], expected = ["largestUnit","roundingIncrement","roundingMode","smallestUnit"];
  const modes = ["ceil","floor","expand","halfCeil","halfFloor","halfEven","halfExpand","halfTrunc","trunc"];
  const ordinary = ["weeks-months","months-years"];
  const pairs = family === "ZonedDateTime" ? ["days-weeks","days-months","days-years",...ordinary] :
    family === "PlainYearMonth" ? ["months-years"] : ordinary;
  let pending, start;
  function fresh(x,proto) {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  wrap(ctor.prototype,method,(target,self,args)=>{
    assert.equal(args.length,2,path);
    assert.equal(pending,undefined,path);
    const [other,options] = args;
    const [a,b] = method === "since" ? [other,self] : [self,other];
    if (start === undefined) {
      fresh(a,ctor.prototype);
      start = a;
    }
    assert.equal(a,start,path);
    fresh(b,ctor.prototype);
    fresh(options,ctx.Object.prototype);
    const keys = ["smallestUnit","largestUnit","roundingMode"];
    if (family === "PlainYearMonth") {
      keys.push("roundingIncrement");
      assert.equal(options.roundingIncrement,2,path);
    }
    assert.deepEqual(Reflect.ownKeys(options),keys,path);
    const reads = [];
    const proxy = new Proxy(options,{get(o,k,r) {
      reads.push(k);
      return Reflect.get(o,k,r);
    }});
    pending = Reflect.apply(target,self,[other,proxy]);
    fresh(pending,ctx.Temporal.Duration.prototype);
    assert.deepEqual(reads,expected,path);
    const sign = ctor.compare(b,a);
    assert.equal(pending.sign,sign,path);
    assert.deepEqual(names.filter(k=>pending[k] !== 0),[options.largestUnit],path);
    units.push([options.roundingMode,sign,options.smallestUnit+"-"+options.largestUnit]);
    return pending;
  });
  wrap(helper,"assertDuration",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.ok(pending,path);
    assert.equal(args[0],pending,path);
    assert.equal(args.length,12,path);
    for (const [i,k] of names.entries()) assert.equal(pending[k],args[i+1],path);
    assert.ok(args[11].endsWith(" "+units.at(-1)[0]),path);
    pending = undefined;
    return Reflect.apply(target,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(pending,undefined,path);
  assert.deepEqual(units,modes.flatMap(mode=>[1,-1].flatMap(sign=>
    pairs.map(pair=>[mode,sign,pair]))),path);
}
