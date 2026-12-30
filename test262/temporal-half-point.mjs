import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape=/^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/roundingmode-half-boundary\.js$/;
const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const modes=["ceil","floor","expand","trunc","halfCeil","halfFloor","halfExpand","halfTrunc","halfEven"];
const order=["largestUnit","roundingIncrement","roundingMode","smallestUnit"];

export function halfPointSite(path) {
  const m=shape.exec(path);
  if (!m) return;
  const [,family,op]=m;
  const count=family==="PlainYearMonth"?2:family==="PlainDate"?4:18;
  return {profile:"temporalHalfPoint",features:["Temporal"],family,op,count};
}

// This realm is discarded after the trace. Bind each options object, array
// iteration and helper result to the same two operands as the default until.
export function observeHalfPoint({path},script,ctx) {
  const {family,op,count}=halfPointSite(path);
  const {Temporal:T,TemporalHelpers:H,assert:A,Object:O}=
    new Script("({Temporal,TemporalHelpers,assert,Object})").runInContext(ctx,{timeout:1000});
  const proto=T[family].prototype, duration=T.Duration.prototype;
  const inputs=new Map(), outputs=new Set(), bags=new Set(), used=new Set();
  const stable=x=>{
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.equal(x.calendarId,"iso8601",path);
    if (family==="ZonedDateTime") assert.equal(x.timeZoneId,"UTC",path);
    const key=x.toString();
    if (inputs.has(x)) assert.equal(inputs.get(x),key,path);
    else inputs.set(x,key);
  };
  const fresh=x=>{
    assert.equal(Object.getPrototypeOf(x),duration,path);
    assert.ok(!outputs.has(x),path);
    outputs.add(x);
    return x;
  };
  const options=(args,k,keys,fn,self,want)=>{
    const obj=args[k], reads=[];
    assert.equal(Object.getPrototypeOf(obj),O.prototype,path);
    assert.ok(!bags.has(obj),path);
    bags.add(obj);
    assert.deepEqual(Reflect.ownKeys(obj),keys,path);
    for (const name of keys) {
      const d=Object.getOwnPropertyDescriptor(obj,name);
      assert.ok(d.writable && d.enumerable && d.configurable,path);
    }
    args[k]=new Proxy(obj,{get(o,name,r) { reads.push(name);return Reflect.get(o,name,r); }});
    const result=Reflect.apply(fn,self,args);
    assert.deepEqual(reads,want,path);
    return result;
  };
  let phase="until", left,right,pending,unit,mode,total,label,done=0,index=0;
  for (const method of ["since","until"]) {
    proto[method]=new Proxy(proto[method],{
      apply(fn,self,args) {
        stable(self);
        stable(args[0]);
        if (phase==="until") {
          assert.equal(method,"until",path);
          assert.equal(args.length,1,path);
          left=self;
          right=args[0];
          assert.notEqual(left,right,path);
          pending=fresh(Reflect.apply(fn,self,args));
          phase="total";
          return pending;
        }
        assert.equal(phase,"round",path);
        assert.equal(method,op,path);
        assert.equal(args.length,2,path);
        assert.equal(self,left,path);
        assert.equal(args[0],right,path);
        const bag=args[1];
        assert.equal(bag.smallestUnit,unit,path);
        mode=bag.roundingMode;
        assert.ok(modes.includes(mode) && !used.has(mode),path);
        used.add(mode);
        pending=fresh(options(args,1,["smallestUnit","roundingMode"],fn,self,order));
        phase="helper";
        return pending;
      }
    });
  }
  duration.total=new Proxy(duration.total,{
    apply(fn,self,args) {
      assert.equal(phase,"total",path);
      assert.equal(self,pending,path);
      assert.equal(args.length,1,path);
      const bag=args[0];
      unit=bag.unit;
      assert.equal(unit,units[Math.floor(done/2)],path);
      const ref=family==="PlainYearMonth"?left.toString()+"-01":left;
      assert.equal(bag.relativeTo,ref,path);
      total=options(args,0,["unit","relativeTo"],fn,self,["relativeTo","unit"]);
      assert.equal(total,1.5+(done%2),path);
      phase="compare";
      return total;
    }
  });
  A.sameValue=new Proxy(A.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,A,path);
      assert.equal(args.length,3,path);
      if (phase==="compare") {
        assert.deepEqual(Array.from(args),[total,total,total+"-"+unit.slice(0,-1)+" duration is on a 0.5 boundary"],path);
        phase="round";
      } else {
        assert.equal(phase,"fields",path);
        const key=units[index++];
        assert.equal(args[0],pending[key],path);
        assert.equal(args[1],args[0],path);
        assert.equal(args[2],label+": "+key+" result"+(key==="nanoseconds"?"":":"),path);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  H.assertDuration=new Proxy(H.assertDuration,{
    apply(fn,self,args) {
      assert.equal(phase,"helper",path);
      assert.equal(self,H,path);
      assert.equal(args.length,12,path);
      assert.equal(args[0],pending,path);
      const fields=units.map(k=>pending[k]);
      assert.deepEqual(Array.from(args).slice(1,11),fields,path);
      const n=Math.abs(pending[unit]), low=Math.floor(total);
      assert.ok(n===low || n===low+1,path);
      const side=op==="since"?(n===low?"toward zero":"away from zero"):(n===low?"down to ":"up to ")+n;
      label=(op==="since"?"-":"")+total+" "+unit+" with "+mode+" rounds "+side;
      assert.equal(args[11],label,path);
      phase="fields";
      index=0;
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(index,10,path);
      phase="round";
      if (used.size===9) {
        used.clear();
        ++done;
        phase="until";
      }
      return result;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([done,phase,used.size,outputs.size,bags.size,inputs.size],
    [count,"until",0,10*count,10*count,3*count/2],path);
  for (const [x,key] of inputs) assert.equal(x.toString(),key,path);
}
