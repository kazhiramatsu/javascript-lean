import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkSignPieces} from "./intl-sign.mjs";

const paths=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/fractionalSecondDigits.js","edf0724feece5a6792d52f91b8f6c86152686e70f69ac40dbccd652c427961e5"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/fractionalSecondDigits.js","a41479d032a9864abef33675017b5e36fe1ed0dbf964f8e73dba6ff893eed35d"]
]);
export const intlSubsecondSite=path=>paths.has(path);
export const intlSubsecondProfile=path=>paths.has(path)?"intlSubsecond":undefined;
export function intlSubsecondMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSubsecondProfile(path),path);
  assert.equal(paths.get(path),row.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-fractionalSecondDigits"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const pad=(n,w)=>String(n).padStart(w,"0");
const stamps=[[3,234],[3,567],[13,987]];
const dateArgs=i=>[2019,7,10,1,2,...stamps[i]];
export const omitDigits=Symbol("omitted");
export const dateOptions=n=>({minute:"numeric",second:"numeric",
  ...(n===omitDigits?{}:{fractionalSecondDigits:n})});
export function clockRows(n,i) {
  const [second,milli]=stamps[i];
  const rows=[["minute","02"],["literal",":"],["second",pad(second,2)]];
  if(typeof n==="number")
    rows.push(["literal","."],["fractionalSecond",pad(Math.floor(milli/(10**(3-n))),n)]);
  return rows;
}
export function clockMessage(n,parts) {
  if(typeof n==="number") return n+" fractionalSecondDigits round down";
  return "no fractionalSecondDigits"+(parts?" round down":"");
}

// Check the locale pattern independently of the supplied source's inputs.
export function preflightClock(ctx,path) {
  for(const n of [omitDigits,undefined,1,2,3]) {
    const f=new ctx.Intl.DateTimeFormat("en",dateOptions(n)),r=f.resolvedOptions();
    assert.ok(["UTC","Etc/UTC"].includes(r.timeZone),path);
    assert.equal(r.calendar,"gregory",path);
    assert.equal(r.numberingSystem,"latn",path);
    assert.equal(r.fractionalSecondDigits,n===omitDigits?undefined:n,path);
    const t=Date.UTC(2020,11,1,11,5,8,99);
    const ps=[["minute","05"],["literal",":"],["second","08"]];
    if(typeof n==="number") ps.push(["literal","."],["fractionalSecond","099".slice(0,n)]);
    checkSignPieces(ctx,f.formatToParts(t),ps,path);
    assert.equal(f.format(t),ps.map(p=>p[1]).join(""),path);
  }
}
export function preflightIntlSubsecond(ctx,path) {
  assert.ok(paths.has(path),path);
  preflightClock(ctx,path);
}

function expectation(n,i,parts) {
  const ps=clockRows(n,i), msg=clockMessage(n,parts);
  const same=(v,m)=>[v,v,m];
  if(!parts) return [ps,[same(ps.map(p=>p[1]).join(""),msg)]];
  const checks=[same(ps.length,`length should be ${ps.length}, ${msg}`)];
  for(const [type,value] of ps) {
    checks.push(same(value,type+" part value. "+msg),same(type,type+" part type. "+msg));
  }
  return [ps,checks];
}

// A range observer can install the shared-separator discovery step first.
// The independent expectations callback must never use the method under test.
export function traceClock(ctx,script,path,range) {
  const parts=path.includes("ToParts/"),method=path.split("/").at(-2);
  const digits=[...(parts?[0,4]:[]),...(parts&&!range?[omitDigits]:[]),undefined,1,2,3];
  const proto=ctx.Intl.DateTimeFormat.prototype,fmt=Object.getOwnPropertyDescriptor(proto,"format");
  const seen=new Set(),undo=[],dates=[],checks=[];
  let phase=range?"discovery":"date", expectedError,dtf,pos=0,index=0,count=0,refs,bound,fnProxy;
  const hook=(o,k,handlers)=>hookNumberUnit(undo,o,k,handlers,path);
  function newObject(o) {
    assert.ok(!seen.has(o),path);
    seen.add(o);
    return o;
  }
  function expect(p) {
    assert.equal(phase,p,`${path} at formatter ${pos}, operation ${index}`);
    assert.equal(checks.length,0,path);
  }
  function prepare() {
    if(pos===digits.length) phase="done";
    else phase=digits[pos]===0||digits[pos]===4?"try":"constructor";
  }
  function invoke(fn,self,args) {
    if(phase==="separator") {
      const out=range.extract(fn,self,args,newObject);
      phase="date";
      return out;
    }
    expect("invoke");
    assert.equal(self,dtf,path);
    const input=range?[dates[0],dates[index+1]]:[dates[index]];
    assert.equal(args.length,input.length,path);
    args.forEach((v,i)=>assert.equal(v,input[i],path));
    refs=input.slice();
    const out=Reflect.apply(fn,self,args);
    assert.equal(refs.length,0,path);
    refs=undefined;
    const n=digits[pos], [ps,expected]=(range?.expectation??expectation)(n,index,parts);
    if(!parts) assert.equal(out,ps.map(r=>r[1]).join(""),path);
    else if(range) range.validate(out,ps,seen);
    else checkSignPieces(ctx,out,ps,path,seen);
    checks.push(...expected);
    phase="compare";
    return out;
  }
  try {
    hook(ctx,"Date",{construct(fn,args,target) {
      expect("date");
      const wanted=dateArgs(dates.length);
      assert.deepEqual(Array.from(args),wanted,path);
      const d=newObject(Reflect.construct(fn,args,target));
      assert.equal(Object.getPrototypeOf(d),fn.prototype,path);
      assert.equal(d.getTime(),Date.UTC(...wanted),path);
      dates.push(d);
      if(dates.length===(range?3:2)) prepare();
      return d;
    }});
    hook(ctx.Date.prototype,"valueOf",{apply(fn,self,args) {
      assert.ok(refs?.length,path);
      assert.equal(args.length,0,path);
      assert.equal(self,refs.shift(),path);
      const ms=Reflect.apply(fn,self,args);
      assert.equal(ms,self.getTime(),path);
      return ms;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      if(phase==="discovery") {
        phase="separator";
        return range.discover(fn,args,target,newObject);
      }
      expect("constructor");
      const n=digits[pos],o=args[1],cfg=dateOptions(n);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(o),Object.keys(cfg),path);
      for(const k of Object.keys(cfg)) assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
        {value:cfg[k],writable:true,configurable:true,enumerable:true},path);
      if(n===0||n===4) {
        try { Reflect.construct(fn,args,target); }
        catch(e) {
          assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
          expectedError=newObject(e);
          phase="caught";
          throw e;
        }
        assert.fail(path);
      }
      dtf=newObject(Reflect.construct(fn,args,target));
      phase="invoke";
      index=0;
      bound=fnProxy=undefined;
      return dtf;
    }});
    if(method==="format") {
      Object.defineProperty(proto,method,{...fmt,get:new Proxy(fmt.get,{apply(fn,self,args) {
        expect("invoke");
        assert.equal(self,dtf,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        if(!bound) {
          bound=newObject(result);
          fnProxy=new Proxy(result,{apply:invoke});
        }
        assert.equal(result,bound,path);
        return fnProxy;
      }})});
      undo.unshift(()=>Object.defineProperty(proto,method,fmt));
    } else hook(proto,method,{apply:invoke});
    if(range&&!parts) hook(proto,"formatRangeToParts",{apply:invoke});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      expect("try");
      const n=digits[pos];
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(args[2],`fractionalSecondDigits ${n} should throw RangeError for out of range`,path);
      phase="constructor";
      expectedError=undefined;
      const cb=new Proxy(args[1],{apply(f,t,x) {
        try { return Reflect.apply(f,t,x); }
        catch(e) { assert.equal(e,expectedError,path); throw e; }
      }});
      const out=Reflect.apply(fn,self,[args[0],cb,args[2]]);
      expect("caught");
      ++count;++pos;
      prepare();
      return out;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(phase,"compare",path);
      assert.deepEqual(Array.from(args),checks.shift(),path);
      const out=Reflect.apply(fn,self,args);
      ++count;
      if(!checks.length) {
        if(++index===2) { ++pos;prepare(); } else phase="invoke";
      }
      return out;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    expect("done");
    assert.equal(pos,digits.length,path);
    if(range) range.done();
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}

export function traceIntlSubsecond(ctx,script,path) {
  preflightIntlSubsecond(ctx,path);
  const count=traceClock(ctx,script,path);
  assert.equal(count,path.includes("ToParts/")?96:8,path);
  return count;
}
