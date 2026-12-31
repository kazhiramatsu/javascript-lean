import assert from "node:assert/strict";
import { Script } from "node:vm";

const keys = ["year","month","monthCode","day","hour","minute","second",
  "millisecond","microsecond","nanosecond","calendar"];
const sites = new Map(["compare","from","equals","since","until","round"].map(method => {
  const round = method === "round";
  const member = method !== "compare" && method !== "from";
  const family = round ? "Duration" : "PlainDate";
  return ["test/built-ins/Temporal/"+family+(member?"/prototype/":"/")+method+"/"+
    (round?"relativeto":"argument")+"-zoneddatetime-slots.js",
    {profile:"temporalZonePrototype",features:["Temporal"],family,method,member}];
}));
export const zonePrototypeSite = path => sites.get(path);
const realm = new Script("({T:Temporal,O:Object,A:assert})");

export function observeZonePrototype({path},script,ctx) {
  const {family,method,member} = zonePrototypeSite(path);
  const {T,O,A} = realm.runInContext(ctx,{timeout:1000});
  const proto = T.ZonedDateTime.prototype;
  const original = Object.getOwnPropertyDescriptors(proto);
  const getters = new Map(), seen = new Set();
  const owner = member ? T[family].prototype : T[family];
  let phase = "snapshot", snapshot, arg, calls = 0, reads = 0;
  const fresh = x => { assert.ok(!seen.has(x),path); seen.add(x); };
  function sameSlot(value) {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.equal(original.epochNanoseconds.get.call(value),0n,path);
    assert.equal(original.timeZoneId.get.call(value),"UTC",path);
    assert.equal(original.calendarId.get.call(value),"iso8601",path);
    if (arg) assert.equal(value,arg,path);
    arg = value;
  }
  function peer(value) {
    fresh(value);
    assert.equal(Object.getPrototypeOf(value),T.PlainDate.prototype,path);
    assert.deepEqual([value.year,value.month,value.day],[1976,11,18],path);
  }
  O.getOwnPropertyDescriptors = new Proxy(O.getOwnPropertyDescriptors,{apply(fn,self,args) {
    assert.equal(phase,"snapshot",path);
    assert.equal(self,O,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],proto,path);
    snapshot = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(snapshot),O.prototype,path);
    for (const key of keys.slice(0,-1)) {
      const old = original[key], saved = snapshot[key];
      assert.equal(typeof old.get,"function",path);
      assert.equal(saved.get,old.get,path);
      assert.equal(saved.set,undefined,path);
      assert.deepEqual([saved.configurable,saved.enumerable],[true,false],path);
    }
    assert.ok(!Object.hasOwn(snapshot,"calendar"),path);
    phase = "define";
    return snapshot;
  }});
  O.defineProperty = new Proxy(O.defineProperty,{apply(fn,self,args) {
    assert.equal(phase,"define",path);
    assert.equal(self,O,path);
    assert.equal(args.length,3,path);
    const [obj,key,desc] = args;
    assert.equal(obj,proto,path);
    assert.equal(key,keys[getters.size],path);
    fresh(desc);
    assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
    assert.equal(typeof desc.get,"function",path);
    fresh(desc.get);
    desc.get = new Proxy(desc.get,{apply(f,receiver,xs) {
      reads++;
      return Reflect.apply(f,receiver,xs);
    }});
    getters.set(key,desc.get);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,obj,path);
    if (getters.size === keys.length) phase = "invoke";
    return result;
  }});
  owner[method] = new Proxy(owner[method],{apply(fn,self,args) {
    assert.equal(phase,"invoke",path);
    assert.equal(args.length,method === "compare" ? 2 : 1,path);
    if (member) {
      if (method === "round") {
        assert.equal(Object.getPrototypeOf(self),T.Duration.prototype,path);
        assert.equal(self.days,365,path);
        assert.deepEqual(Reflect.ownKeys(args[0]),["relativeTo","largestUnit"],path);
        assert.equal(args[0].largestUnit,"years",path);
        sameSlot(args[0].relativeTo);
      } else {
        peer(self);
        sameSlot(args[0]);
      }
    } else {
      assert.equal(self,owner,path);
      sameSlot(args[calls]);
      if (method === "compare") peer(args[1-calls]);
    }
    const x = Reflect.apply(fn,self,args);
    if (method === "compare") assert.equal(x,calls === 0 ? -1 : 1,path);
    else if (method === "equals") assert.equal(x,false,path);
    else if (method === "from") {
      assert.notEqual(x,arg,path);
      assert.equal(Object.getPrototypeOf(x),T.PlainDate.prototype,path);
      assert.deepEqual([x.year,x.month,x.day],[1970,1,1],path);
    } else {
      assert.equal(Object.getPrototypeOf(x),T.Duration.prototype,path);
      const days = Date.UTC(1976,10,18) / 86400000;
      assert.equal(x.toString(),method === "round" ? "P1Y" :
        (method === "since" ? "P" : "-P")+days+"D",path);
    }
    if (++calls === (method === "compare" ? 2 : 1)) phase = "assert";
    return x;
  }});
  A.compareArray = new Proxy(A.compareArray,{apply(fn,self,args) {
    assert.equal(self,A,path);
    assert.equal(phase,"assert",path);
    assert.equal(args.length,2,path);
    for (const xs of args) {
      assert.ok(Array.isArray(xs),path);
      assert.equal(xs.length,0,path);
      fresh(xs);
    }
    phase = "done";
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(phase,"done",path);
  sameSlot(arg);
  assert.equal(reads,0,path);
  for (const [k,get] of getters) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto,k),
      {get,set:undefined,enumerable:false,configurable:k !== "calendar"},path);
    if (original[k]) assert.equal(snapshot[k].get,original[k].get,path);
  }
}
