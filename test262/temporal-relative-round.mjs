import assert from "node:assert/strict";
import { Script } from "node:vm";

const pattern=/^test\/built-ins\/Temporal\/Duration\/prototype\/round\/roundingmode-(ceil|floor|expand|trunc|halfCeil|halfFloor|halfExpand|halfEven|halfTrunc)\.js$/;
const fields=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const order=["largestUnit","relativeTo","roundingIncrement","roundingMode","smallestUnit"];
const snapshot=x=>fields.map(k=>x[k]);
export function relativeRoundSite(path) {
  const match=pattern.exec(path);
  if (match) return {profile:"temporalRelativeRound",features:["Temporal"],mode:match[1]};
}

// Keep the original run untouched. The observer runs in a fresh realm,
// linking each negation, options object and result to the correct pair.
export function observeRelativeRound({path},script,ctx) {
  const {mode}=relativeRoundSite(path);
  const {Temporal:T,TemporalHelpers:H}=new Script("({Temporal,TemporalHelpers})")
    .runInContext(ctx,{timeout:1000});
  const proto=T.Duration.prototype, seen=new Set(), dates=[];
  const fresh=x=>{
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  };
  let original, initial, negated, pending, count=0;
  proto.negated=new Proxy(proto.negated,{
    apply(fn,self,args) {
      assert.equal(count%2,1,path);
      assert.equal(self,original,path);
      assert.equal(args.length,0,path);
      assert.ok(!negated && !pending,path);
      negated=Reflect.apply(fn,self,args);
      fresh(negated);
      assert.deepEqual(snapshot(negated),initial.map(x=>x===0?0:-x),path);
      return negated;
    }
  });
  proto.round=new Proxy(proto.round,{
    apply(fn,self,args) {
      if (count===0) { original=self; fresh(self); initial=snapshot(self); }
      const index=count%2;
      assert.ok(!pending,path);
      assert.equal(self,index?negated:original,path);
      assert.equal(args.length,1,path);
      const [bag]=args;
      assert.ok(!seen.has(bag),path);
      seen.add(bag);
      assert.deepEqual(Reflect.ownKeys(bag),["smallestUnit","relativeTo","roundingMode"],path);
      assert.equal(bag.roundingMode,mode,path);
      assert.equal(bag.smallestUnit,fields[Math.floor(count/2)],path);
      const date=bag.relativeTo;
      assert.equal(Object.getPrototypeOf(date),T.PlainDate.prototype,path);
      if (count<2) dates.push(date);
      assert.equal(date,dates[index],path);
      const gets=[];
      pending=Reflect.apply(fn,self,[new Proxy(bag,{
        get(target,key,receiver) {gets.push(key);return Reflect.get(target,key,receiver);}
      })]);
      assert.deepEqual(gets,order,path);
      fresh(pending);
      negated=undefined;
      return pending;
    }
  });
  H.assertDuration=new Proxy(H.assertDuration,{
    apply(fn,self,args) {
      assert.equal(args.length,12,path);
      assert.equal(self,H,path);
      assert.equal(args[0],pending,path);
      assert.deepEqual(snapshot(pending),Array.from(args).slice(1,11),path);
      const unit=fields[Math.floor(count/2)];
      const detail=count%2?"rounding mode = "+mode+", negative case":"roundingMode = "+mode+", positive case";
      assert.equal(args[11],"rounds to "+unit+" ("+detail+")",path);
      const result=Reflect.apply(fn,self,args);
      count++;
      pending=undefined;
      return result;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.equal(count,2*fields.length,path);
  assert.notEqual(dates[0],dates[1],path);
  assert.deepEqual(snapshot(original),initial,path);
  assert.ok(!negated && !pending,path);
}
