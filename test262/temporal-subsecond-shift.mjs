import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|ZonedDateTime|PlainDateTime|PlainTime)\/prototype\/(add|subtract)\/\2-large-subseconds\.js$/;
const duration = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = [...duration].sort();
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const date = ["year","month","monthCode","day"];
const width = [3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n];
const intrinsic = new Script("({T:Temporal,H:typeof TemporalHelpers==='undefined'?undefined:TemporalHelpers,A:assert,R:RangeError,O:Object.prototype})");
const bindings = Object.fromEntries(Object.entries({Instant:"i",ZonedDateTime:"zdt",
  PlainDateTime:"pdt",PlainTime:"t"}).map(([family,id])=>
  [family,new Script("["+id+"1,"+id+"2,bigNumber]")]));
const big = 9007199254740990976n;
const day = 86400000000000n;
const bound = 100000000n*day;

export function subsecondShiftSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,op] = hit;
  const plain = family.startsWith("Plain");
  return {family,op,plain,profile:plain?"temporalSubsecondShiftPlain":"temporalSubsecondShift",
    features:["Temporal"]};
}

function fields(obj,names) {
  return names.map(k=>obj[k]);
}

// Use UTC only for the civil date, setting the full year explicitly so year
// zero is preserved. The clock and duration stay exact down to nanoseconds.
function coordinate(family,obj,path) {
  if (family==="Instant" || family==="ZonedDateTime") {
    if (family==="ZonedDateTime") {
      assert.equal(obj.timeZoneId,"UTC",path);
      assert.equal(obj.offsetNanoseconds,0,path);
      assert.equal(obj.calendarId,"iso8601",path);
    }
    return obj.epochNanoseconds;
  }
  let ns = fields(obj,time).reduce((n,x,i)=>n+BigInt(x)*width[i],0n);
  if (family==="PlainDateTime") {
    assert.equal(obj.calendarId,"iso8601",path);
    const d = new Date(0);
    d.setUTCFullYear(obj.year,obj.month-1,obj.day);
    assert.equal(obj.monthCode,"M"+String(obj.month).padStart(2,"0"),path);
    ns += BigInt(d.getTime())*1000000n;
  }
  return ns;
}

export function observeSubsecondShift({path},script,ctx) {
  const {family,op,plain} = subsecondShiftSite(path);
  const {T,H,A,R,O} = intrinsic.runInContext(ctx,{timeout:1000});
  const D = T.Duration, proto = T[family].prototype;
  const clock = family==="PlainTime";
  const names = clock ? time : [...date,...time];
  const receivers = [], errors = new Set(), fresh = new Set(), matrix = new Set();
  let input, pending, checking = false, index = 0, marks = 0;
  function distinct(obj,prototype) {
    assert.equal(Object.getPrototypeOf(obj),prototype,path);
    assert.ok(!fresh.has(obj),path);
    fresh.add(obj);
  }
  wrap(D,"from",(fn,self,args)=>{
    assert.equal(self,D,path);
    assert.equal(args.length,1,path);
    assert.ok(!input && !pending && index<20,path);
    const bag = args[0];
    distinct(bag,O);
    const own = Reflect.ownKeys(bag);
    assert.equal(own.length,1,path);
    const k = duration.indexOf(own[0]);
    const block = index<8 ? 0 : index<14 ? 1 : 2;
    assert.ok(k >= (block===0?6:7),path);
    const value = BigInt(bag[own[0]]);
    const abs = block===0 ? BigInt(Number.MAX_SAFE_INTEGER) : big;
    assert.equal(value,index%2===0?abs:-abs,path);
    matrix.add([block,k,value].join("/"));
    assert.equal(matrix.size,index+1,path);
    const order = [];
    const observed = new Proxy(bag,{get(o,key,recv) {
      order.push(key);
      return Reflect.get(o,key,recv);
    }});
    const obj = Reflect.apply(fn,self,[observed]);
    assert.deepEqual(order,keys,path);
    distinct(obj,D.prototype);
    const slots = duration.map((_,j)=>j===k?Number(value):0);
    assert.deepEqual(fields(obj,duration),slots,path);
    input = {obj,slots,delta:value*width[k-4]};
    return obj;
  });
  wrap(proto,op,(fn,self,args)=>{
    const late = index>=14;
    const j = Number(late);
    if (!receivers[j]) {
      distinct(self,proto);
      receivers[j] = self;
    }
    assert.equal(receivers[j],self,path);
    assert.equal(args.length,1,path);
    assert.ok(input && input.obj===args[0],path);
    const {obj,slots,delta} = input;
    input = undefined;
    const start = coordinate(family,self,path);
    const midnight = family==="PlainDateTime" ? BigInt(Date.UTC(2020,1,29))*1000000n : 0n;
    const initial = late ? (family==="PlainDateTime"?-62167219200000000000n:0n)
      : plain ? midnight+3447747612578n : 1582966647747612578n;
    assert.equal(start,initial,path);
    const ns = start + (op==="add"?delta:-delta);
    const abs = ns<0n ? -ns : ns;
    const fail = !clock && (plain ? abs>=bound+day : abs>bound);
    assert.equal(fail,checking,path);
    index++;
    let result;
    try { result = Reflect.apply(fn,self,args); }
    catch (error) {
      assert.ok(fail,path);
      assert.equal(error.constructor,R,path);
      distinct(error,R.prototype);
      errors.add(error);
      throw error;
    } finally {
      assert.equal(coordinate(family,self,path),start,path);
      assert.deepEqual(fields(obj,duration),slots,path);
    }
    assert.ok(!fail,path);
    distinct(result,proto);
    const expected = clock ? (ns%day+day)%day : ns;
    assert.equal(coordinate(family,result,path),expected,path);
    pending = {result,expected};
    return result;
  });
  wrap(plain?H:A,plain?"assert"+family:"sameValue",(fn,self,args)=>{
    assert.equal(self,plain?H:A,path);
    assert.ok(pending && !checking,path);
    if (plain) {
      assert.equal(args[0],pending.result,path);
      assert.deepEqual(Array.from(args).slice(1),fields(pending.result,names),path);
    } else {
      assert.deepEqual(Array.from(args),[pending.expected,pending.expected],path);
    }
    pending = undefined;
    marks++;
    return Reflect.apply(fn,self,args);
  });
  wrap(A,"throws",(fn,self,args)=>{
    assert.ok(!checking && !pending && !input,path);
    assert.equal(self,A,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],R,path);
    const before = errors.size;
    checking = true;
    const result = Reflect.apply(fn,self,args);
    checking = false;
    assert.equal(errors.size,before+1,path);
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  const [first,last,value] = bindings[family].runInContext(ctx,{timeout:1000});
  assert.equal(first,receivers[0],path);
  assert.equal(last,receivers[1],path);
  assert.equal(BigInt(value),big,path);
  assert.ok(!pending && !checking && !input,path);
  assert.deepEqual([index,marks,errors.size],[20,clock?20:8,clock?0:12],path);
}
