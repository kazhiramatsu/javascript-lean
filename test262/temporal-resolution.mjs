import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/(largest|smallest)unit-plurals-accepted\.js$/;

export function resolutionSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method,side] = hit;
  return { family,method,key:side+"Unit",profile:"temporalResolution",features:["Temporal"] };
}

// Observe the original helper in a fresh realm. Record the identity
// of both callback results and compare the ten public component values.
export function observeResolution({path},script,ctx) {
  const { family,method,key } = resolutionSite(path);
  const helper = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const units = pluralUnits(family), fields = pluralUnits("PlainDateTime");
  const bags = new Set(), results = new Set();
  let receiver, other, singular, plural, invoked = 0, equal = 0, compared = 0;
  wrap(helper,"checkPluralUnitsAccepted",(target,self,args)=>{
    assert.equal(++invoked,1,path);
    assert.equal(self,helper,path);
    assert.equal(args.length,2,path);
    assert.equal(typeof args[0],"function",path);
    assert.deepEqual(Array.from(args[1]),units.map(u=>u.slice(0,-1)),path);
    return Reflect.apply(target,self,args);
  });
  wrap(proto,method,(target,self,args)=>{
    assert.equal(invoked,1,path);
    assert.equal(args.length,2,path);
    const [arg,opts] = args;
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(Object.getPrototypeOf(arg),proto,path);
    if (!receiver) {
      receiver = self;
      other = arg;
      assert.equal(ctor.compare(self,arg),method === "since" ? 1 : -1,path);
    }
    assert.equal(self,receiver,path);
    assert.equal(arg,other,path);
    assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(opts),[key],path);
    assert.ok(!bags.has(opts),path);
    bags.add(opts);
    assert.equal(compared,equal,path);
    const second = results.size === equal*2+1;
    assert.equal(results.size,equal*2+Number(second),path);
    assert.equal(opts[key],second ? units[equal] : units[equal].slice(0,-1),path);
    const d = Reflect.apply(target,self,args);
    assert.equal(Object.getPrototypeOf(d),ctx.Temporal.Duration.prototype,path);
    assert.ok(!results.has(d),path);
    results.add(d);
    if (second) plural = d;
    else singular = d;
    return d;
  });
  wrap(helper,"assertDurationsEqual",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(results.size,2*(equal+1),path);
    assert.equal(args[0],plural,path);
    assert.equal(args[1],singular,path);
    assert.notEqual(plural,singular,path);
    assert.equal(args[2],"Plural "+units[equal]+" produces the same result as singular "+units[equal].slice(0,-1),path);
    for (const f of fields) assert.equal(plural[f],singular[f],f);
    equal++;
    return Reflect.apply(target,self,args);
  });
  wrap(helper,"assertDuration",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(++compared,equal,path);
    assert.equal(args[0],plural,path);
    assert.equal(args.length,12,path);
    for (const [i,f] of fields.entries()) assert.equal(singular[f],args[i+1],f);
    return Reflect.apply(target,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.deepEqual([invoked,equal,compared,results.size,bags.size],
    [1,units.length,units.length,units.length*2,units.length*2],path);
}
