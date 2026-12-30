import assert from "node:assert/strict";
import {Script} from "node:vm";

const cases=new Map();
const register=(family,op,file,count,variant)=>{
  const method=["compare","from"].includes(op)?op:"prototype/"+op;
  cases.set("test/built-ins/Temporal/"+family+"/"+method+"/"+file+".js",
    {profile:"temporalOffsetMismatch",features:["Temporal"],family,op,count,variant});
};
for (const op of ["compare","round","total"])
  register("Duration",op,"relativeto-string-wrong-offset",2,"clash");
register("Duration","round","throws-on-wrong-offset-for-zoned-date-time-relative-to",1,"seconds");
register("Duration","total","throws-on-wrong-offset-for-zoneddatetime-relativeto",1,"seconds");
for (const op of ["compare","from","equals","since","until"])
  register("ZonedDateTime",op,"argument-propertybag-offset-not-agreeing-with-timezone",
    ["compare","from"].includes(op)?2:1,"numeric");
register("ZonedDateTime","from","offset-does-not-match-iana-time-zone",4,"utc");

export const offsetMismatchSite=path=>cases.get(path);

const fields=["calendar","day","hour","microsecond","millisecond","minute","month",
  "monthCode","nanosecond","offset","second","timeZone","year"];
const parts=["years","months","weeks","days","hours","minutes","seconds","milliseconds",
  "microseconds","nanoseconds"];
const components=d=>parts.map(p=>d[p]);

// The main pass has already executed the original Script. Track every
// subsequent abrupt exit and retain the identity of reused arguments.
export function observeOffsetMismatch({path},script,ctx) {
  const {family,op,count,variant}=cases.get(path);
  const {T,O,A,R}=new Script("({T:Temporal,O:Object,A:assert,R:RangeError})")
    .runInContext(ctx,{timeout:1000});
  const relative=family==="Duration",ctor=T[family],compare=op==="compare",from=op==="from";
  const owner=compare || from?ctor:ctor.prototype;
  let phase="ready",index=0,receiver,second,original;
  const errors=new Set(),options=new Set();
  const literal=(obj,keys)=>{
    assert.equal(Object.getPrototypeOf(obj),O.prototype,path);
    assert.deepEqual(Reflect.ownKeys(obj),keys,path);
    for (const k of keys)
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),
        {value:obj[k],writable:true,configurable:true,enumerable:true},path);
  };
  owner[op]=new Proxy(owner[op],{apply(fn,self,args) {
    assert.equal(phase,"calling",path);
    phase="inside";
    const explicit=from && index%2===1;
    assert.equal(args.length,compare?(relative?3:2):explicit?2:1,path);
    if (from || compare) assert.equal(self,ctor,path);
    const log=[],want=[];
    const watch=(obj,prefix="")=>new Proxy(obj,{get(target,k,receiver) {
      log.push(prefix+k);
      return Reflect.get(target,k,receiver);
    }});
    if (relative) {
      const pos=compare?2:0,opts=args[pos],operand=compare?args[0]:self;
      assert.equal(Object.getPrototypeOf(operand),ctor.prototype,path);
      assert.ok(!options.has(opts),path);
      options.add(opts);
      const earlier=variant==="clash" && !index;
      assert.equal(opts.relativeTo,earlier?"2000-01-01T00:00+05:30[UTC]":
        variant==="seconds"?"1971-01-01T00:00+02:00[-00:44:30]":"1971-01-01T00:00+02:00[-00:44]",path);
      if (compare) {
        literal(opts,["relativeTo"]);
        receiver??=operand;
        second??=args[1];
        assert.equal(operand,receiver,path);
        assert.equal(args[1],second,path);
        assert.notEqual(receiver,second,path);
        assert.equal(Object.getPrototypeOf(second),ctor.prototype,path);
        assert.deepEqual(components(operand),[0,0,0,31,0,0,0,0,0,0],path);
        assert.deepEqual(components(second),[0,1,0,0,0,0,0,0,0,0],path);
      } else {
        assert.notEqual(receiver,operand,path);
        receiver=operand;
        assert.deepEqual(components(operand),earlier?[1,0,0,0,24,0,0,0,0,0]:
          op==="round"?Array(10).fill(5):[0,0,0,0,0,0,0,2,31,0],path);
        const unit=op==="total"?"unit":earlier?"largestUnit":"smallestUnit";
        literal(opts,[unit,"relativeTo"]);
        assert.equal(opts[unit],op==="total"?(earlier?"days":"months"):earlier?"years":"seconds",path);
        if (op==="round") want.push("largestUnit");
      }
      want.push("relativeTo");
      args[pos]=watch(opts);
    } else {
      const pos=compare?index:0,val=args[pos];
      if (!from) {
        const peer=compare?args[1-index]:self;
        receiver??=peer;
        assert.equal(peer,receiver,path);
        assert.equal(Object.getPrototypeOf(peer),ctor.prototype,path);
        assert.equal(peer.epochNanoseconds,0n,path);
        assert.equal(peer.timeZoneId,"+01:00",path);
      }
      if (index<2) {
        const utc=variant==="utc";
        original??=val;
        assert.equal(val,original,path);
        literal(val,["year","month","day",...(utc?["hour"]:[]),"offset","timeZone"]);
        assert.deepEqual([val.year,val.month,val.day,val.hour,val.offset,val.timeZone],
          utc?[2020,3,8,1,"-04:00","UTC"]:[2021,10,28,undefined,"-07:00","+01:00"],path);
        args[pos]=watch(val);
        want.push(...fields);
      } else assert.equal(val,"2020-03-08T01:00-04:00[UTC]",path);
      if (explicit) {
        const opts=args[1];
        assert.ok(!options.has(opts),path);
        options.add(opts);
        literal(opts,["offset"]);
        assert.equal(opts.offset,"reject",path);
        args[1]=watch(opts,"options.");
        want.push("options.disambiguation","options.offset","options.overflow");
      }
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),R.prototype,path);
      assert.equal(e.constructor,R,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      assert.deepEqual(log,want,path+" at assertion "+index);
      phase="thrown";
      throw e;
    }
    assert.fail(path);
  }});
  A.throws=new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(phase,"ready",path);
    assert.ok(index<count,path);
    assert.equal(self,A,path);
    assert.equal(args[0],R,path);
    assert.equal(typeof args[1],"function",path);
    phase="calling";
    const result=Reflect.apply(fn,self,args);
    assert.equal(phase,"thrown",path);
    phase="ready";
    ++index;
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([phase,index,errors.size],["ready",count,count],path);
}
