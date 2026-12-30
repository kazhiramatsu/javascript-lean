import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/round\/(smallestunit-plurals-accepted|smallestunit-string-shorthand|accepts-plural-units|accepts-string-parameter-for-smallestunit)\.js$/;
export function roundUnitsSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,style] = hit;
  const inline = style.startsWith("accepts-");
  if (inline && family !== "Instant") return;
  return {family,inline,paired:style === "smallestunit-plurals-accepted",
    plural:style.includes("plural"),features:inline ? ["Temporal"] : ["Temporal","arrow-function"],profile:"temporalRoundUnits"};
}

// The helper compares the plural to the singular. The inline callbacks
// compare in call order. Observe every result before delegating.
export function observeRoundUnits({path},script,ctx) {
  const {family,inline,paired,plural} = roundUnitsSite(path);
  const H = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const proto = ctx.Temporal[family].prototype;
  const units = pluralUnits(family).slice(family === "Instant" || family === "PlainTime" ? 0 : 3)
    .map(s => s.slice(0,-1));
  const results = new Set(), bags = new Set();
  let input, first, second, checked = 0, calls = 0, passes = 0;
  wrap(H,"checkPluralUnitsAccepted",(fn,self,args)=>{
    assert.ok(paired,path);
    assert.equal(self,H,path);
    assert.equal(calls,passes*units.length*2,path);
    assert.equal(checked,passes*units.length,path);
    assert.deepEqual(Array.from(args[1]),units,path);
    passes++;
    return Reflect.apply(fn,self,args);
  });
  wrap(proto,"round",(fn,self,args)=>{
    input ??= self;
    assert.equal(self,input,path);
    assert.equal(Object.getPrototypeOf(input),proto,path);
    assert.equal(args.length,1,path);
    const next = calls%2 === 1;
    const short = paired ? passes === 2 : inline ? !plural && !next : next;
    const name = units[checked%units.length] + (plural && next ? "s" : "");
    assert.equal(Math.floor(calls/2),checked,path);
    if (paired) assert.equal(passes,1 + Math.floor(checked/units.length),path);
    const keys = [];
    if (short) assert.equal(args[0],name,path);
    else {
      const options = args[0];
      assert.ok(!bags.has(options),path);
      bags.add(options);
      assert.deepEqual(Reflect.ownKeys(options),["smallestUnit"],path);
      assert.equal(options.smallestUnit,name,path);
      args[0] = new Proxy(options,{get(target,key,receiver) {
        keys.push(key);
        return Reflect.get(target,key,receiver);
      }});
    }
    const out = Reflect.apply(fn,self,args);
    assert.deepEqual(keys,short ? [] : ["roundingIncrement","roundingMode","smallestUnit"],path);
    assert.equal(Object.getPrototypeOf(out),proto,path);
    assert.ok(!results.has(out) && out !== self,path);
    results.add(out);
    if (next) second = out;
    else first = out;
    calls++;
    return out;
  });
  wrap(H,"assert"+family+"sEqual",(fn,self,args)=>{
    assert.equal(calls,2*(checked+1),path);
    assert.equal(args[0],inline ? first : second,path);
    assert.equal(args[1],inline ? second : first,path);
    const unit = units[checked%units.length];
    if (inline) assert.equal(args.length,2,path);
    else assert.equal(args[2],paired ? "Plural " + unit + "s produces the same result as singular " + unit :
      '"' + unit + '" as first argument to round is equivalent to options bag',path);
    checked++;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(passes,paired ? 2 : 0,path);
  assert.equal(checked,units.length*(paired ? 2 : 1),path);
  assert.equal(calls,2*checked,path);
}
