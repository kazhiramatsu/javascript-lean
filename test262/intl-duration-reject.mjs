import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/invalid-arguments-throws.js","7e8d4447be69ffe0ea2f4a5fb77153b2957018aef5bd594e0ccd11ea8053757f"],
  ["test/intl402/DurationFormat/prototype/format/invalid-negative-duration-throws.js","43fd63c9728c0b777dfdec0b65531b42603b8b14c754dc6fa5cd75163b0d8fe9"],
  ["test/intl402/DurationFormat/prototype/formatToParts/invalid-arguments-throws.js","41ac3b9d053ab23fa8e53d651f7ea3bfa29f4aec5828f5a05e1d76588e428503"],
  ["test/intl402/DurationFormat/prototype/formatToParts/invalid-negative-duration-throws.js","584f13f3470b73bc146072a821abb35634f8e1eea7dd93d12c5f22f27d83dfa0"]
]);
export const intlDurationRejectSite=path=>files.has(path);
export function intlDurationRejectMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationReject",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const durationKeys=Object.freeze(["days","hours","microseconds","milliseconds",
  "minutes","months","nanoseconds","seconds","weeks","years"]);
const units=["years","months","weeks","days","hours","minutes","seconds","milliseconds",
  "microseconds","nanoseconds"];

export function watchDurationBag(ctx,path,x,entries) {
  assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(x),Object.keys(entries),path);
  for(const [k,v] of Object.entries(entries))
    assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),
      {value:v,enumerable:true,writable:true,configurable:true},path);
  const seen=[];
  const proxy=new Proxy(x,{
    get(o,k,r) {
      seen.push(k);
      return Reflect.get(o,k,r);
    }
  });
  return {proxy,readThrough(k){
    if(k!==undefined) assert.ok(durationKeys.includes(k),path);
    assert.deepEqual(seen,k===undefined?durationKeys.slice():durationKeys.slice(0,durationKeys.indexOf(k)+1),path);
  }};
}

export function traceIntlDurationReject(ctx,script,path) {
  assert.ok(files.has(path),path);
  const parts=path.includes("/formatToParts/");
  const mixed=path.endsWith("/invalid-negative-duration-throws.js");
  const extra=parts&&!mixed;
  const method=parts?"formatToParts":"format", service=ctx.Intl.DurationFormat;
  const undo=[], unique=new Set(), errObjects=new Set(), sentinel=Symbol("symbol");
  const table=mixed?[{hours:-1,minutes:10},{hours:2,minutes:-10}]:
    [undefined,null,true,-12,-12n,1,2n,{}, {year:1}, {years:undefined},sentinel,"bad string"];
  if(extra) for(const bad of [2.5,-Infinity]) for(const unit of units) table.push({[unit]:bad});
  let current, receiver, list, phase="new", index=0, loops=0;
  try {
    hookNumberUnit(undo,ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"new",path);
        assert.equal(args.length,0,path);
        assert.equal(target,ctx.Intl.DurationFormat,path);
        receiver=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(receiver),service.prototype,path);
        phase="ready";
        return receiver;
      }
    },path);
    if(extra) hookNumberUnit(undo,ctx.Array.prototype,"forEach",{
      apply(fn,self,args) {
        assert.equal(index,12+10*loops,path);
        assert.ok(loops<2,path);
        assert.equal(phase,"ready",path);
        if(!loops) list=self;
        assert.equal(self,list,path);
        assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(self),units,path);
        assert.equal(args.length,1,path);
        const start=index;
        const cb=new Proxy(args[0],{
          apply(method,that,values) {
            assert.equal(phase,"ready",path);
            const j=index-start;
            assert.ok(j<10,path);
            assert.equal(that,undefined,path);
            assert.equal(values.length,3,path);
            assert.equal(values[0],units[j],path);
            assert.equal(values[1],j,path);
            assert.equal(values[2],self,path);
            phase="item";
            const out=Reflect.apply(method,that,values);
            assert.equal(out,undefined,path);
            assert.equal(index,start+j+1,path);
            assert.equal(phase,"ready",path);
            return out;
          }
        });
        const out=Reflect.apply(fn,self,[cb]);
        assert.equal(out,undefined,path);
        assert.equal(index,start+10,path);
        assert.deepEqual(Array.from(self),units,path);
        loops++;
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,index<12?"ready":"item",path);
        assert.ok(index<table.length,path);
        assert.equal(args.length,mixed?2:3,path);
        if(!mixed) assert.equal(typeof args[2],"string",path);
        current=mixed||index>=11?ctx.RangeError:ctx.TypeError;
        assert.equal(args[0],current,path);
        assert.equal(typeof args[1],"function",path);
        phase="call";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"thrown",path);
        phase="ready";
        index++;
        return out;
      }
    },path);
    hookNumberUnit(undo,service.prototype,method,{
      apply(fn,self,args) {
        assert.equal(phase,"call",path);
        assert.equal(self,receiver,path);
        assert.equal(args.length,1,path);
        const expected=table[index], x=args[0];
        let watched;
        if(expected===sentinel) {
          assert.equal(typeof x,"symbol",path);
          assert.equal(x.description,undefined,path);
        } else if(expected!==null&&typeof expected==="object") {
          assert.ok(!unique.has(x),path);
          unique.add(x);
          watched=watchDurationBag(ctx,path,x,expected);
        } else assert.equal(x,expected,path);
        phase="inside";
        try {
          Reflect.apply(fn,self,watched?[watched.proxy]:args);
        } catch(error) {
          assert.equal(phase,"inside",path);
          assert.equal(Object.getPrototypeOf(error),current.prototype,path);
          assert.ok(!errObjects.has(error),path);
          errObjects.add(error);
          if(watched) watched.readThrough(index<12?undefined:units[(index-12)%10]);
          phase="thrown";
          throw error;
        }
        assert.fail("Expected a duration conversion failure at "+index+" in "+path);
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(phase,"ready",path);
    assert.equal(index,table.length,path);
    assert.equal(errObjects.size,index,path);
    assert.equal(loops,extra?2:0,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
