import assert from "node:assert/strict";
import { Script } from "node:vm";

const site = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|ZonedDateTime)\/(from|compare|prototype\/(?:add|subtract))\/argument-string-(negative-fractional-units|fractional-units-rounding-mode)\.js$/;
const samples = {Duration:"blank",Instant:"epoch",PlainDateTime:"datetime",PlainTime:"midnight",ZonedDateTime:"epoch"};
const read = (realm,name) => new Script(name).runInContext(realm,{timeout:1000});

export function durationStringSite(path) {
  const match = site.exec(path);
  if (!match) return;
  const [,family,method,topic] = match, negative = topic.startsWith("negative");
  const op = method.split("/").at(-1), member = op === "add" || op === "subtract";
  if (!member && family !== "Duration") return;
  if (!negative && family === "PlainDate") return;
  const helper = op !== "compare" && family !== "Instant" && family !== "ZonedDateTime";
  return {family,op,member,negative,profile:helper ? "temporalDurationStringHelper" : "temporalDurationString"};
}

// Leave the original run unchanged. In the second realm pair each call with
// exactly one top-level assertion. The helper may have its own nested checks.
export function observeDurationString(row,script,original,ctx) {
  const path = row.path;
  const {family,op,member,negative,profile} = durationStringSite(path);
  const helper = profile === "temporalDurationStringHelper", compare = op === "compare";
  const ctor = ctx.Temporal[family], owner = member ? ctor.prototype : ctor;
  const size = compare ? 4 : op === "from" && !negative ? 8 : 2;
  const values = new Set(), inputs = new Set(), pairs = new Map();
  // In the pinned negative-minute case the last message says second
  // argument, but both calls pass the string first. Follow the source.
  const start = negative ? [0,1,0,0] : [0,0,1,1];
  let calls = 0, checks = 0, receiver, actual;
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    assert.equal(calls,checks,path);
    assert.ok(calls < size,path);
    assert.equal(args.length,compare ? 2 : 1,path);
    if (member) {
      receiver ??= self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(self),owner,path);
    } else assert.equal(self,ctor,path);
    const index = compare ? start[calls] : 0, text = args[index];
    assert.equal(typeof text,"string",path);
    if (negative) assert.ok(text.startsWith("-"),path);
    if (compare) {
      const other = args[1-index];
      assert.equal(Object.getPrototypeOf(other),ctor.prototype,path);
      if (negative ? calls % 2 === 0 : calls < 2) {
        assert.ok(!pairs.has(text) && !values.has(other),path);
        pairs.set(text,other);
        values.add(other);
      } else {
        assert.equal(pairs.get(text),other,path);
        pairs.delete(text);
      }
    }
    inputs.add(text);
    const out = Reflect.apply(fn,self,args);
    if (compare) {
      assert.equal(out,0,path);
      actual = out;
    } else {
      assert.ok(!values.has(out) && out !== self,path);
      assert.equal(Object.getPrototypeOf(out),ctor.prototype,path);
      values.add(out);
      actual = helper ? out : out.epochNanoseconds;
      if (!helper) assert.equal(typeof actual,"bigint",path);
    }
    calls++;
    return out;
  }});
  const harness = helper ? ctx.TemporalHelpers : ctx.assert;
  const key = helper ? "assert"+family : "sameValue";
  harness[key] = new Proxy(harness[key],{apply(fn,self,args) {
    assert.equal(self,harness,path);
    assert.equal(calls,checks+1,path);
    assert.equal(args[0],actual,path);
    if (!helper) assert.equal(args[1],actual,path);
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(calls,size,path);
  assert.equal(checks,size,path);
  assert.equal(inputs.size,compare ? 2 : size,path);
  assert.equal(pairs.size,0,path);
  if (member) {
    const name = negative ? "instance" : samples[family];
    assert.equal(receiver,read(ctx,name),path);
    const first = read(original,name);
    assert.notEqual(first,receiver,path);
    assert.equal(Object.getPrototypeOf(first),original.Temporal[family].prototype,path);
  }
}
