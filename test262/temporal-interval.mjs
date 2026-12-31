import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const paths = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(since|until)\/basic\.js$/;

export function intervalProfile(path) {
  if (paths.test(path)) return "temporalInterval";
}

const labels = ["date","date2","later","date19971201","date20010618","date20001201",
  "date20010601","date20000101","date20001007"];
const pairs = [[1,0],[2,0],[3,4],[5,6],[7,8],[7,8]];
const units = ["days","days","years","months","weeks","days"];
const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const stamp = duration => fields.map(k=>duration[k]);

const bindings = new Script("({dates:["+labels.join(",")+"],earlier,duration})");
const helper = new Script("TemporalHelpers");

function snapshot(ctx,path) {
  const {dates,earlier,duration} = bindings.runInContext(ctx,{timeout:1000});
  assert.equal(earlier,dates[0],path);
  assert.equal(new Set(dates).size,labels.length,path);
  assert.equal(ctx.duration,duration,path);
  return {dates,duration};
}

// Check every result at the point where the helper consumes it.
// The saved value must be the identical object. Applying its inverse
// operation must recover the other operand, including time and zone.
export function observeInterval({path},script,original,ctx) {
  const [,family,method] = paths.exec(path);
  const before = snapshot(original,path);
  const owner = ctx.Temporal[family];
  const H = helper.runInContext(ctx,{timeout:1000});
  const dates = [], results = [], bags = new Set();
  let pending;
  wrap(owner,"from",(fn,self,args)=>{
    assert.equal(self,owner,path);
    assert.equal(args.length,1,path);
    const bag = args[0];
    assert.equal(Object.hasOwn(bag,"calendar"),false,path);
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    const out = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(out),owner.prototype,path);
    assert.equal(out.calendarId,"iso8601",path);
    for (const k of Reflect.ownKeys(bag)) {
      assert.equal(out[k === "timeZone" ? "timeZoneId" : k],bag[k],path);
    }
    assert.equal(String(out),String(before.dates[dates.length]),path);
    dates.push(out);
    return out;
  });
  wrap(owner.prototype,method,(fn,self,args)=>{
    const index = results.length;
    assert.ok(!pending && index < pairs.length,path);
    assert.equal(args.length,2,path);
    const [one,two] = pairs[index];
    assert.equal(self,dates[one],path);
    assert.equal(args[0],dates[two],path);
    assert.ok(!bags.has(args[1]),path);
    bags.add(args[1]);
    assert.deepEqual(Reflect.ownKeys(args[1]),["largestUnit"],path);
    assert.equal(args[1].largestUnit,units[index],path);
    assert.equal(ctx.duration,index < 2 ? undefined : results[index-1],path);
    const out = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(out),ctx.Temporal.Duration.prototype,path);
    assert.ok(!results.includes(out),path);
    const recovered = method === "since" ? self.subtract(out) : self.add(out);
    assert.ok(recovered.equals(args[0]),path);
    return pending = out;
  });
  wrap(H,"assertDuration",(fn,self,args)=>{
    assert.ok(pending,path);
    assert.equal(self,H,path);
    assert.equal(args.length,12,path);
    assert.equal(args[0],pending,path);
    assert.equal(ctx.duration,results.length ? pending : undefined,path);
    assert.deepEqual(Array.from(args).slice(1,11),stamp(pending),path);
    assert.equal(typeof args[11],"string",path);
    results.push(pending);
    pending = undefined;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:3000});
  assert.equal(pending,undefined,path);
  assert.equal(dates.length,labels.length,path);
  assert.equal(results.length,pairs.length,path);
  const after = snapshot(ctx,path);
  dates.forEach((date,i)=>assert.equal(after.dates[i],date,path));
  assert.equal(after.duration,results.at(-1),path);
  assert.deepEqual(stamp(after.duration),stamp(before.duration),path);
}
