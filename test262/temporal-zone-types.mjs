import assert from "node:assert/strict";
import {Script} from "node:vm";

const entries=new Map();
function register(family,ops,prefix="",receiver=true) {
  for (const op of ops) {
    const method=op==="constructor"?"":(receiver?"prototype/":"")+op+"/";
    const file=family+"/"+method+prefix+"timezone-wrong-type.js";
    entries.set("test/built-ins/Temporal/"+file,{family,op,receiver});
  }
}
register("Duration",["round","total"],"relativeto-propertybag-");
register("Duration",["compare"],"relativeto-propertybag-",false);
register("Instant",["toString","toZonedDateTimeISO"]);
register("PlainDate",["toZonedDateTime"]);
register("PlainDateTime",["toZonedDateTime"]);
register("ZonedDateTime",["constructor"],"",false);
register("ZonedDateTime",["compare","from"],"argument-propertybag-",false);
register("ZonedDateTime",["equals","since","until"],"argument-propertybag-");
register("ZonedDateTime",["withTimeZone"]);

export function zoneTypesSite(path) {
  const info=entries.get(path);
  if (info) return {...info,profile:"temporalZoneTypes",features:["BigInt","Symbol","Temporal"]};
}

const leading=["calendar","day","hour","microsecond","millisecond","minute",
  "month","monthCode","nanosecond","offset","second","timeZone"];
const primitives=[null,true,"",1,19761118,1n];

export function observeZoneTypes({path},script,ctx) {
  const {family,op,receiver}=zoneTypesSite(path);
  const {T,O,A,R,E}=new Script("({T:Temporal,O:Object,A:assert,R:RangeError,E:TypeError})")
    .runInContext(ctx,{timeout:1000});
  const ctor=T[family],create=op==="constructor",relative=family==="Duration";
  const both=op==="compare" && !relative,repeat=both?2:1,count=(create?7:9)*repeat;
  const errors=new Set(),fresh=new Set(),samples=new Map();
  let index=0,phase="ready",held,coercions=0,access=0;
  function literal(value,keys) {
    assert.equal(Object.getPrototypeOf(value),O.prototype,path);
    assert.ok(!fresh.has(value),path);
    fresh.add(value);
    assert.deepEqual(Reflect.ownKeys(value),keys,path);
  }
  function sample(value,i) {
    if (samples.has(i)) return assert.equal(value,samples.get(i),path);
    samples.set(i,value);
    if (i<6) return assert.equal(value,primitives[i],path);
    if (i===6) return assert.equal(typeof value,"symbol",path);
    assert.equal(Object.getPrototypeOf(value),i===7?O.prototype:T.Duration.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),[],path);
    Object.defineProperty(value,Symbol.toPrimitive,{get() { ++coercions; return ()=>"UTC"; }});
    if (family==="PlainDate")
      Object.defineProperty(value,"timeZone",{get() { ++access; return undefined; }});
  }
  function observe(self,args,perform) {
    assert.equal(phase,"inside",path);
    const i=Math.floor(index/repeat),fault=i===2?R:E;
    assert.equal(args.length,create?2:op==="compare"?(relative?3:2):1,path);
    if (receiver || both) {
      const peer=both?args[1-index%2]:self;
      assert.equal(Object.getPrototypeOf(peer),ctor.prototype,path);
      held??=peer;
      assert.equal(peer,held,path);
      if (family==="ZonedDateTime") {
        assert.equal(peer.epochNanoseconds,0n,path);
        assert.equal(peer.timeZoneId,"UTC",path);
      } else if (relative) assert.equal(peer.toString(),"P1Y",path);
      else if (family==="Instant") assert.equal(peer.epochNanoseconds,0n,path);
      else assert.deepEqual([peer.year,peer.month,peer.day],[2000,5,2],path);
    }
    if (!receiver && !create) assert.equal(self,ctor,path);
    const reads=[],want=[];
    const wrap=(object,prefix="")=>new Proxy(object,{get(target,key,r) {
      reads.push(prefix+key);
      const value=Reflect.get(target,key,r);
      return key==="relativeTo"?wrap(value,"relativeTo."):value;
    }});
    if (create) {
      assert.equal(args[0],0n,path);
      sample(args[1],i);
    } else if (op==="toString") {
      literal(args[0],["timeZone"]);
      sample(args[0].timeZone,i);
      want.push("fractionalSecondDigits","roundingMode","smallestUnit","timeZone");
      args[0]=wrap(args[0]);
    } else if (relative || (family==="ZonedDateTime" && op!=="withTimeZone")) {
      const pos=relative?args.length-1:index%repeat;
      const options=args[pos],bag=relative?options.relativeTo:options;
      if (relative) {
        if (receiver) {
          const unit=op==="round"?"largestUnit":"unit";
          literal(options,[unit,"relativeTo"]);
          assert.equal(options[unit],"months",path);
          if (op==="round") want.push(unit);
        } else {
          literal(options,["relativeTo"]);
          for (let k=0;k<2;++k) {
            assert.equal(Object.getPrototypeOf(args[k]),ctor.prototype,path);
            assert.ok(!fresh.has(args[k]),path);
            fresh.add(args[k]);
            assert.equal(args[k].toString(),k?"PT0S":"P1Y",path);
          }
        }
        want.push("relativeTo");
      }
      literal(bag,["year","month","day","timeZone"]);
      assert.deepEqual([bag.year,bag.month,bag.day],[relative || op==="from"?2000:2020,5,2],path);
      sample(bag.timeZone,i);
      want.push(...leading.map(k=>(relative?"relativeTo.":"")+k));
      args[pos]=wrap(options);
    } else sample(args[0],i);
    try {
      perform();
    } catch (error) {
      assert.deepEqual(reads,want,path);
      assert.equal(Object.getPrototypeOf(error),fault.prototype,path);
      assert.equal(error.constructor,fault,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      phase="threw";
      throw error;
    }
    assert.fail(path);
  }
  if (create) {
    T[family]=new Proxy(ctor,{construct(fn,args,target) {
      return observe(undefined,args,()=>Reflect.construct(fn,args,target));
    }});
  } else {
    const holder=receiver?ctor.prototype:ctor;
    holder[op]=new Proxy(holder[op],{apply(fn,self,args) {
      return observe(self,args,()=>Reflect.apply(fn,self,args));
    }});
  }
  A.throws=new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(phase,"ready",path);
    assert.ok(index<count,path);
    assert.equal(self,A,path);
    assert.equal(args[0],Math.floor(index/repeat)===2?R:E,path);
    assert.equal(typeof args[1],"function",path);
    phase="inside";
    const result=Reflect.apply(fn,self,args);
    assert.equal(phase,"threw",path);
    ++index;
    phase="ready";
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([phase,index,errors.size,coercions],["ready",count,count,0],path);
  assert.equal(access,family==="PlainDate"?2:0,path);
}
