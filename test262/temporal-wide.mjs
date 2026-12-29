import assert from "node:assert/strict";
import { wrapUnitMethod as wrap, pluralUnits } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDateTime|ZonedDateTime)\/prototype\/(since|until)\/float64-representable-integer\.js$/;

export function wideSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  return { family,method,profile:"temporalWide",features:["Temporal"] };
}

// Independently derive the values from the input coordinates. The
// first rounding and rounding after addition take place on different
// integers. No pre-conversion nanosecond total is reused by toString.
export function observeWide({path},script,ctx) {
  const {family,method} = wideSite(path);
  const ctor = ctx.Temporal[family], D = ctx.Temporal.Duration, dp = D.prototype;
  const fields = pluralUnits("PlainDateTime");
  const getters = new Map(fields.map(k=>[k,Object.getOwnPropertyDescriptor(dp,k).get]));
  const get = (d,k)=>Reflect.apply(getters.get(k),d,[]);
  function position(x) {
    assert.equal(Object.getPrototypeOf(x),ctor.prototype,path);
    return (family === "PlainDateTime" ? x.toZonedDateTime("UTC") : x).epochNanoseconds;
  }
  let result, incremented, micros, nano, text, trace = [];
  function slots(d) {
    assert.equal(Object.getPrototypeOf(d),dp,path);
    for (const key of fields) {
      const expected = key === "microseconds" ? micros : key === "nanoseconds" ? nano : 0;
      assert.equal(get(d,key),expected,path);
    }
  }
  wrap(ctor.prototype,method,(target,self,args)=>{
    trace.push(method);
    assert.equal(args.length,2,path);
    const [other,options] = args;
    assert.deepEqual(Reflect.ownKeys(options),["largestUnit"],path);
    assert.equal(options.largestUnit,"microseconds",path);
    const delta = (method === "since" ? -1n : 1n) * (position(other)-position(self));
    const raw = delta / 1000n;
    micros = Number(raw);
    nano = Number(delta % 1000n);
    assert.notEqual(BigInt(micros),raw,path);
    const stored = BigInt(micros)*1000n+BigInt(nano);
    const magnitude = stored < 0n ? -stored : stored;
    const fraction = (magnitude%1000000000n).toString().padStart(9,"0").replace(/0+$/,"");
    text = (stored < 0n ? "-" : "")+"PT"+(magnitude/1000000000n)+(fraction ? "."+fraction : "")+"S";
    result = Reflect.apply(target,self,args);
    slots(result);
    return result;
  });
  const desc = Object.getOwnPropertyDescriptor(dp,"microseconds");
  Object.defineProperty(dp,"microseconds",{...desc,get:new Proxy(desc.get,{
    apply(target,self,args) {
      trace.push("get");
      assert.equal(self,result,path);
      assert.equal(args.length,0,path);
      const value = Reflect.apply(target,self,args);
      assert.equal(value,micros,path);
      return value;
    }
  })});
  wrap(dp,"toString",(target,self,args)=>{
    trace.push("toString");
    assert.equal(self,result,path);
    assert.equal(args.length,0,path);
    const printed = Reflect.apply(target,self,args);
    assert.equal(printed,text,path);
    return printed;
  });
  wrap(dp,"add",(target,self,args)=>{
    trace.push("add");
    assert.equal(self,result,path);
    assert.equal(args.length,1,path);
    assert.deepEqual(Reflect.ownKeys(args[0]),["microseconds"],path);
    assert.equal(args[0].microseconds,1,path);
    assert.equal(Number(BigInt(micros)+1n),micros,path);
    incremented = Reflect.apply(target,self,args);
    assert.notEqual(incremented,result,path);
    slots(incremented);
    slots(result);
    return incremented;
  });
  wrap(D,"compare",(target,self,args)=>{
    trace.push("compare");
    assert.equal(self,D,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],incremented,path);
    assert.equal(args[1],result,path);
    const comparison = Reflect.apply(target,self,args);
    assert.equal(comparison,0,path);
    return comparison;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.deepEqual(trace,[method,"get","toString","add","compare"],path);
}
