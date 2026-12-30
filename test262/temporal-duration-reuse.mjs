import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map(["all-negative","all-positive","partial-positive"].map(label =>
  ["test/built-ins/Temporal/Duration/prototype/with/"+label+".js",
    {profile:"temporalDurationReuse", features:["Temporal"], partial:label==="partial-positive"}]));
export const durationReuseSite = path => cases.get(path);

const env = new Script("({T:Temporal,H:TemporalHelpers,O:Object})");
const keys = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];

// Check that every receiver borrows the same argument identities in
// order. Compare snapshots again at the end to detect delayed writes.
export function observeDurationReuse({path},script,ctx) {
  const {T,H,O} = env.runInContext(ctx,{timeout:1000});
  const {partial} = durationReuseSite(path);
  const width = partial ? 5 : 1, height = partial ? 2 : 4;
  const receivers = new Map(), records = new Map(), results = new Map(), cycle = [];
  const proto = T.Duration.prototype;
  const fields = x => keys.map(k=>x[k]);
  // Build descriptor snapshots in the observer realm for strict comparison.
  const snapshot = bag => Object.getOwnPropertyNames(bag).map(k=>[k,Object.getOwnPropertyDescriptor(bag,k)]);
  let last, subject, checked = 0;
  proto.with = new Proxy(proto.with,{apply(fn,self,args) {
    assert.equal(checked,results.size,path);
    assert.equal(args.length,1,path);
    const bag = args[0];
    assert.equal(O.getPrototypeOf(bag),O.prototype,path);
    assert.equal(O.getPrototypeOf(self),proto,path);
    const col = checked % width;
    if (col === 0) {
      assert.ok(!receivers.has(self) && !results.has(self),path);
      subject = self;
      receivers.set(self,fields(self));
    }
    assert.equal(self,subject,path);
    if (checked < width) {
      assert.ok(!records.has(bag),path);
      cycle.push(bag);
      const before = snapshot(bag);
      assert.equal(before.length,partial ? 2 : 10,path);
      for (const [key,d] of before) {
        assert.ok(keys.includes(key) && Number.isSafeInteger(d.value),path);
        assert.deepEqual(d,{value:d.value,enumerable:true,configurable:true,writable:true},path);
      }
      records.set(bag,before);
    }
    assert.equal(bag,cycle[col],path);
    assert.deepEqual(snapshot(bag),records.get(bag),path);
    const expected = keys.map((k,i) => Object.hasOwn(bag,k) ? bag[k] : receivers.get(self)[i]);
    last = Reflect.apply(fn,self,args);
    assert.equal(O.getPrototypeOf(last),proto,path);
    assert.ok(!results.has(last) && !receivers.has(last),path);
    assert.deepEqual(fields(last),expected,path);
    results.set(last,expected);
    return last;
  }});
  H.assertDuration = new Proxy(H.assertDuration,{apply(fn,self,args) {
    assert.equal(args[0],last,path);
    assert.equal(++checked,results.size,path);
    assert.deepEqual(Array.from(args.slice(1,11)),results.get(last),path);
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(checked,width*height,path);
  assert.equal(records.size,width,path);
  assert.equal(receivers.size,height,path);
  for (const [bag,original] of records) assert.deepEqual(snapshot(bag),original,path);
  for (const [value,original] of [...receivers,...results]) assert.deepEqual(fields(value),original,path);
}
