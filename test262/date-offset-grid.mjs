// The pinned caller has one direct invocation and the pinned helper has
// no reflection on the wrapped functions. No source generation is allowed.
import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const profile = "dateOffsetGrid";
const method = "runDSTOffsetCachingTestsFraction";
const helper = "sm/non262-Date-shell.js";
const digest = "0e99cd29d9dfd26172a733cb336921bd9212667778f745702ff4c382febdfc5d";
const cases = new Map([
  ["test/staging/sm/Date/dst-offset-caching-1-of-8.js",
    {profile,part:1,sha256:"1aade89cbf92b7a397fb89854e161ce2bcc503bddd51ae2566084864ef04ea34"}],
  ["test/staging/sm/Date/dst-offset-caching-2-of-8.js",
    {profile,part:2,sha256:"2054829162634e9b8d585ef9009839d3e04db827e53b4362e6273d95fc682e4c"}],
  ["test/staging/sm/Date/dst-offset-caching-3-of-8.js",
    {profile,part:3,sha256:"554b9dbf15727d71e2c8691284ebc528765cd958e0f15ca93e0e356194e51c32"}],
  ["test/staging/sm/Date/dst-offset-caching-4-of-8.js",
    {profile,part:4,sha256:"9d18cceff19d2a13229bd89cbf31b311722ebd3f97557019cdb34dbdbdde7b0b"}],
  ["test/staging/sm/Date/dst-offset-caching-5-of-8.js",
    {profile,part:5,sha256:"650c8ee071febeb36534b0be42d67cf3fdea4ae91099fe02009e6c8ea4d5ae4b"}],
  ["test/staging/sm/Date/dst-offset-caching-6-of-8.js",
    {profile,part:6,sha256:"346569351d93928a0f09dd37f97dd8c0a06447ba50ebe5bbaced6f503fcdc5eb"}],
  ["test/staging/sm/Date/dst-offset-caching-7-of-8.js",
    {profile,part:7,sha256:"09a5cd25fed3065c90c99f6b051a6e8aa3ae6082d0ddb4c2f0341ffdcea1c83d"}],
  ["test/staging/sm/Date/dst-offset-caching-8-of-8.js",
    {profile,part:8,sha256:"3625c3fc7db833c88e6890ebbf089637dd838839a3074b7cbcd72d9ed42b868e"}]
]);
const gate = pinned(cases,new Map([
  [profile,{flags:[],modes:["sloppy","strict"],includes:[helper]}]
]),new Map([...scripts,[helper,digest]]));

export function preflight(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),false,row.path);
  return true;
}

// Closed form in pairs of gaps, independent of the helper's recurrence.
const maximum = 2145859200;
const size = 39;
function timestamp(n) {
  if (n === 0) return 0;
  if (n === 1) return 2592000000;
  if (n === 2) return 2145859200000;
  const x = n - 3;
  return (1268553600 - 67*86400 + (Math.floor(x/2)*181 + (x%2)*98)*3600)*1000;
}
const times = Array.from({length:size},(_,i) => timestamp(i));
const opposite = times.map(t => (t + maximum/2) % maximum);

export const dateOffsetGrid = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const path = row.path;
  gate.requireSource(row,spec,source);
  assert.equal(process.env.TZ,"UTC",path);
  assert.equal(new ctx.Intl.DateTimeFormat("en").resolvedOptions().timeZone,"UTC",path);
  const lo = Math.floor((spec.part-1)*size/8);
  const end = Math.floor(spec.part*size/8);
  const proto = ctx.Date.prototype;
  const original = ctx[method];
  const set = proto.setTime;
  const get = proto.getTime;
  const offset = proto.getTimezoneOffset;
  const same = ctx.assert.sameValue;
  let entered = false, active = false, finished = false;
  let pending = null, tick = 0, base = 0, comparisons = 0;
  let i = lo, j = 0, k = 0, w = 0;
  let writes = 0, reads = 0, checks = 0, cells = 0;

  function fail(reason) {
    throw new Error(`${path} (${mode}) ${reason} at baseline ${base}, [${i},${j},${k},${w}], tick ${tick}`);
  }
  function expected() {
    const a = base < size ? base : i;
    switch (tick) {
      case 0: return 0;
      case 1: return maximum;
      case 2:
      case 4: return opposite[a];
      case 3:
      case 5:
      case 6: return times[a];
      case 7: return times[j];
      case 8: return times[k];
      case 9: return times[w];
      default: fail("unexpected visit");
    }
  }
  function setTime(t) {
    if (!active || i >= end || arguments.length !== 1 || pending !== null ||
        comparisons !== 0 || !Object.is(t,expected())) fail("setTime order or value");
    if (Object.getPrototypeOf(this) !== proto || !Number.isNaN(get.call(this)))
      fail("invalid initial Date");
    const result = set.call(this,t);
    if (!Object.is(result,t) || !Object.is(get.call(this),t)) fail("stored time");
    pending = this;
    writes++;
    return result;
  }
  function getTimezoneOffset() {
    if (!active || pending === null || pending !== this || arguments.length !== 0)
      fail("getTimezoneOffset order or receiver");
    const result = offset.call(this);
    if (!Object.is(result,0)) fail("nonzero or negative zero UTC result");
    reads++;
    pending = null;
    tick++;
    if (base < size) {
      if (tick === 7) { base++; tick = 0; }
    } else if (tick === 10) {
      tick = 0;
      comparisons = 4;
    }
    return result;
  }
  function sameValue(a,b) {
    if (!active || !comparisons || arguments.length !== 2 ||
        !Object.is(a,0) || !Object.is(b,0)) fail("SameValue order or sign");
    const result = same.call(this,a,b);
    checks++;
    if (--comparisons === 0) {
      cells++;
      if (++w === size) {
        w = 0;
        if (++k === size) {
          k = 0;
          if (++j === size) { j = 0; i++; }
        }
      }
    }
    return result;
  }
  function run(part,parts) {
    if (entered || arguments.length !== 2 || part !== spec.part || parts !== 8)
      fail("wrong partition or extra call");
    entered = true;
    active = true;
    try {
      const result = original.call(this,part,parts);
      finished = true;
      return result;
    } finally {
      active = false;
      proto.setTime = set;
      proto.getTimezoneOffset = offset;
      ctx.assert.sameValue = same;
      ctx[method] = original;
    }
  }
  proto.setTime = setTime;
  proto.getTimezoneOffset = getTimezoneOffset;
  ctx.assert.sameValue = sameValue;
  ctx[method] = run;

  return result => {
    assert.equal(result,undefined,path);
    assert.ok(entered && finished && !active && pending === null,path);
    assert.deepEqual([base,tick,comparisons,i,j,k,w],[39,0,0,end,0,0,0],path);
    const wanted = spec.part === 1 ? 237276 : 296595;
    assert.equal(cells,wanted,path);
    assert.equal(writes,273 + 10*wanted,path);
    assert.equal(reads,writes,path);
    assert.equal(checks,4*wanted,path);
    assert.equal(ctx[method],original,path);
    assert.equal(proto.setTime,set,path);
    assert.equal(proto.getTimezoneOffset,offset,path);
    assert.equal(ctx.assert.sameValue,same,path);
  };
});
