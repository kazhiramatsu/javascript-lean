import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = {
  Instant:["ZonedDateTime","checkToTemporalInstantFastPath"],
  PlainDate:["PlainDateTime","checkPlainDateTimeConversionFastPath"],
  PlainTime:["PlainDateTime","checkPlainDateTimeConversionFastPath"],
  PlainDateTime:["PlainDate","checkToTemporalPlainDateTimeFastPath"],
};

export function fastSite(path) {
  const hit = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime)\/(prototype\/)?(from|compare|equals|since|until)\/argument-(\w+)\.js$/.exec(path);
  if (!hit) return;
  const [,family,proto,method,kind] = hit;
  if ((family === "PlainTime" && method !== "from") ||
      !!proto !== ["equals","since","until"].includes(method)) return;
  const [input,helper] = route[family];
  if (kind !== input.toLowerCase()) return;
  return {family,method,proto:!!proto,input,helper,profile:"temporalFast",
    features:["Temporal"]};
}

// The accessors become non-configurable during the helper call. Inspect
// and forward those definitions before they take effect. Run the pristine
// helper separately, before this instrumented realm.
export function observeFast({path},script,ctx) {
  const {family,method,proto,input,helper} = fastSite(path);
  const tools = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const ctor = ctx.Temporal[family];
  const keys = family === "Instant" ? ["toString"] : [
    "year","month","monthCode","day","hour","minute","second",
    "millisecond","microsecond","nanosecond","calendar"];
  const args = new Set(), getters = new Set(), results = new Set(), peers = [];
  let defining, active, calls = 0, invoked = 0, gets = 0;
  wrap(ctx.Object,"defineProperty",(fn,self,a)=>{
    if (!defining) return Reflect.apply(fn,self,a);
    const [obj,k,d] = a;
    assert.equal(self,ctx.Object,path);
    assert.equal(a.length,3,path);
    defining.obj ??= obj;
    assert.equal(obj,defining.obj,path);
    assert.equal(k,keys[defining.keys.length],path);
    assert.equal(typeof d.get,"function",path);
    assert.ok(!getters.has(d.get),path);
    getters.add(d.get);
    const get = new Proxy(d.get,{apply(target,receiver,values) {
      ++gets;
      return Reflect.apply(target,receiver,values);
    }});
    defining.keys.push(k);
    const result = Reflect.apply(fn,self,[obj,k,{...d,get}]);
    assert.equal(result,obj,path);
    const desc = Object.getOwnPropertyDescriptor(obj,k);
    assert.deepEqual([desc.get,desc.set,desc.enumerable,desc.configurable],[get,undefined,false,false],path);
    return result;
  });
  wrap(tools,helper,(fn,self,a)=>{
    assert.equal(self,tools,path);
    assert.equal(calls,invoked,path);
    assert.equal(a.length,family === "PlainDate" && method === "compare" ? 2 : 1,path);
    ++calls;
    defining = {keys:[]};
    a[0] = new Proxy(a[0],{apply(cb,receiver,values) {
      assert.equal(values.length,1,path);
      const [value] = values;
      assert.equal(Object.getPrototypeOf(value),ctx.Temporal[input].prototype,path);
      assert.equal(defining.obj,value,path);
      assert.deepEqual(defining.keys,keys,path);
      assert.ok(!args.has(value),path);
      args.add(value);
      defining = undefined;
      active = value;
      assert.equal(Reflect.apply(cb,receiver,values),undefined,path);
      assert.equal(invoked,calls,path);
      assert.equal(gets,0,path);
      active = undefined;
    }});
    const result = Reflect.apply(fn,self,a);
    assert.equal(invoked,calls,path);
    return result;
  });
  wrap(proto ? ctor.prototype : ctor,method,(fn,self,a)=>{
    assert.ok(active,path);
    assert.equal(++invoked,calls,path);
    if (proto) assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
    else assert.equal(self,ctor,path);
    if (method === "compare") {
      const width = family === "PlainDate" ? 3 : 1;
      const pos = calls <= width ? 0 : 1;
      assert.equal(a.length,2,path);
      assert.equal(a[pos],active,path);
      const other = a[1-pos];
      assert.equal(Object.getPrototypeOf(other),ctor.prototype,path);
      if (!pos) {
        assert.ok(!peers.includes(other),path);
        peers.push(other);
      } else assert.equal(other,peers[calls-width-1],path);
    } else {
      assert.equal(a.length,1,path);
      assert.equal(a[0],active,path);
    }
    const out = Reflect.apply(fn,self,a);
    if (method === "from" || method === "since" || method === "until") {
      assert.equal(Object.getPrototypeOf(out),(method === "from" ? ctor : ctx.Temporal.Duration).prototype,path);
      assert.ok(out !== active && out !== self && !results.has(out),path);
      results.add(out);
    }
    assert.equal(gets,0,path);
    return out;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls,method === "compare" ? family === "PlainDate" ? 6 : 2 : 1,path);
  assert.equal(getters.size,calls * keys.length,path);
  assert.equal(gets,0,path);
}
