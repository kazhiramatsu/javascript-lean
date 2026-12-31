import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/offset-timezone-gmt-same.js","754557cfb31ddeca21ba8aae8e99ed6121a85d6d7972946fbe39c0e65ae89c92"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/offset-timezone-correct.js","0b68535898daaf255f07e768b209fd42f2fab7017a800f62cc6a206c6e472952"]
]);
const [named,parts]=files.keys();
export const intlZoneClockSite=path=>files.has(path);

export function intlZoneClockMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlZoneClock",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const iso="1995-12-17T03:24:56Z";
const time=Date.UTC(1995,11,17,3,24,56);
const two=n=>String(n).padStart(2,"0");
const style=(zone,pair)=>pair?
  {timeZone:zone,dateStyle:"short",timeStyle:"short"}:{timeZone:zone,timeStyle:"short"};

function cases(path) {
  const pair=path===named;
  assert.ok(pair||path===parts,path);
  const offsets=pair?["+0300","+1400","+02","+13:00","-07:00","-12","-0900"]:
    ["+0301","+1412","+02","+13:49","-07:56","-12","-0914","-10:03","-0509"];
  return offsets.map(zone=>{
    const sign=zone[0],h=Number(zone.slice(1,3)),m=Number(zone.slice(3).replace(":",""));
    const minutes=(sign==="+"?1:-1)*(h*60+m);
    const point=new Date(time+minutes*60000);
    const local=sign+two(h)+":"+two(m);
    const other="Etc/GMT"+(sign==="+"?"-":"+")+h;
    const expected=pair?other:
      {hour:String(point.getUTCHours()%12||12),minute:two(point.getUTCMinutes())};
    return {zone,point,local,other,expected};
  });
}

function resolved(path,fmt,expected,pair) {
  const r=fmt.resolvedOptions();
  assert.deepEqual([r.locale,r.numberingSystem,r.calendar,r.hourCycle,r.timeStyle,r.dateStyle,r.timeZone],
    ["en","latn","gregory","h12","short",pair?"short":undefined,expected],path);
}

// The UTC control observes the actual short pattern at the shifted instant.
// The independent date and time fields check the fixed-zone registry entries.
export function preflightIntlZoneClock(ctx,path) {
  const D=ctx.Intl.DateTimeFormat,pair=path===named;
  const utc=new D("en",style("UTC",pair));
  resolved(path,utc,"UTC",pair);
  return cases(path).map(entry=>{
    const {zone,point,local,other,expected}=entry;
    const format=new D("en",style(zone,pair));
    resolved(path,format,local,pair);
    if(pair) {
      const fixed=new D("en",style(other,true));
      resolved(path,fixed,other,true);
      const fields=new D("en",{timeZone:other,year:"numeric",month:"numeric",day:"numeric",
        hour:"numeric",minute:"numeric",second:"numeric",hourCycle:"h23"}).formatToParts(time);
      const numbers=["year","month","day","hour","minute","second"].map(k=>
        Number(fields.find(p=>p.type===k).value));
      assert.deepEqual(numbers,[point.getUTCFullYear(),point.getUTCMonth()+1,point.getUTCDate(),
        point.getUTCHours(),point.getUTCMinutes(),point.getUTCSeconds()],path);
      return {...entry,render:utc.format(point.getTime())};
    }
    const parts=Array.from(utc.formatToParts(point.getTime()),p=>[p.type,p.value]);
    assert.deepEqual(parts.map(p=>p[0]),["hour","literal","minute","literal","dayPeriod"],path);
    assert.deepEqual([parts[0][1],parts[2][1]],[expected.hour,expected.minute],path);
    return entry;
  });
}

export function observeIntlZoneClock(row,script,ctx) {
  const {path}=row;
  intlZoneClockMetadata(row,"intlZoneClock");
  const events=preflightIntlZoneClock(ctx,path);
  const pair=path===named;
  const fp=ctx.Intl.DateTimeFormat.prototype;
  const undo=[],seen=new Set(),queue=[];
  const hook=(obj,k,h)=>hookNumberUnit(undo,obj,k,h,path);
  const formatters=[];
  let date,entries,active,received,previous;
  let entered=0,started=0,calls=0,filters=0,reads=0,checked=0;
  function format(fn,self,args) {
    assert.equal(self,formatters[calls],path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],date,path);
    assert.equal(started,entered*(pair?2:1),path);
    if (pair) assert.equal(reads,calls+1,path);
    const {zone,expected,other,render}=active;
    const value=Reflect.apply(fn,self,args);
    if(pair) {
      assert.equal(value,render,path);
      if(calls%2===0) previous=value;
      else queue.push([previous,value,zone+" vs. "+other+":"]);
    } else {
      assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(value,x=>x.type),["hour","literal","minute","literal","dayPeriod"],path);
      for(const k of [1,3,4]) assert.equal(typeof value[k].value,"string",path);
      assert.deepEqual([value[0].value,value[2].value],[expected.hour,expected.minute],path);
      received=value;
    }
    calls++;
    return value;
  }
  try {
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(target,ctx.Date,path);
      assert.equal(date,undefined,path);
      assert.deepEqual(Array.from(args),[iso],path);
      date=Reflect.construct(fn,args,target);
      assert.equal(date.getTime(),time,path);
      return date;
    }});
    hook(ctx.Object,"entries",{apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.ok(date,path);
      assert.equal(entries,undefined,path);
      assert.equal(args.length,1,path);
      const obj=args[0];
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(obj),events.map(e=>e.zone),path);
      entries=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(entries),ctx.Array.prototype,path);
      assert.equal(entries.length,events.length,path);
      for(let i=0;i<entries.length;i++) {
        const row=entries[i], {zone,expected}=events[i];
        assert.equal(Object.getPrototypeOf(row),ctx.Array.prototype,path);
        assert.equal(row.length,2,path);
        assert.equal(row[0],zone,path);
        assert.equal(row[1],obj[zone],path);
        if(pair) assert.equal(row[1],expected,path);
        else {
          assert.equal(Object.getPrototypeOf(row[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(row[1]),["hour","minute"],path);
          assert.deepEqual({...row[1]},expected,path);
        }
      }
      return entries;
    }});
    hook(ctx.Array.prototype,"forEach",{apply(fn,self,args) {
      if(self!==entries) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      const callback=new Proxy(args[0],{apply(target,that,values) {
        const i=entered++;
        assert.equal(values.length,3,path);
        assert.equal(values[0],entries[i],path);
        assert.equal(values[1],i,path);
        assert.equal(values[2],entries,path);
        active=events[i];
        const out=Reflect.apply(target,that,values);
        assert.equal(out,undefined,path);
        assert.equal(checked,entered*(pair?1:2),path);
        assert.equal(calls,entered*(pair?2:1),path);
        assert.equal(queue.length,0,path);
        active=undefined;
        return out;
      }});
      return Reflect.apply(fn,self,[callback]);
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      // The named-zone case constructs both formatters before the first read.
      assert.equal(calls,(entered-1)*(pair?2:1),path);
      assert.ok(started<entered*(pair?2:1),path);
      const second=pair&&started%2===1;
      const key=second?active.other:active.zone;
      const audit=checkedDateOptions(ctx,path,args[1],style(key,pair));
      const fmt=Reflect.construct(fn,["en",audit.proxy],target);
      audit.at(dateOptionKeys.length);
      assert.ok(!seen.has(fmt),path);
      seen.add(fmt);
      formatters.push(fmt);
      resolved(path,fmt,second?key:active.local,pair);
      started++;
      return fmt;
    }});
    if(pair) {
      const d=Object.getOwnPropertyDescriptor(fp,"format");
      const get=new Proxy(d.get,{apply(fn,self,args) {
        assert.equal(self,formatters[calls],path);
        assert.equal(reads,calls,path);
        assert.equal(args.length,0,path);
        reads++;
        return new Proxy(Reflect.apply(fn,self,args),{apply:format});
      }});
      Object.defineProperty(fp,"format",{...d,get});
      undo.unshift(()=>Object.defineProperty(fp,"format",d));
    } else {
      hook(fp,"formatToParts",{apply:format});
      hook(ctx.Array.prototype,"filter",{apply(fn,self,args) {
        if(self!==received) return Reflect.apply(fn,self,args);
        assert.equal(args.length,1,path);
        const slot=filters%2===0?0:2, key=slot===0?"hour":"minute";
        let n=0;
        const callback=new Proxy(args[0],{apply(target,that,values) {
          assert.equal(values[0],received[n],path);
          assert.equal(values[1],n,path);
          assert.equal(values[2],received,path);
          const value=Reflect.apply(target,that,values);
          assert.equal(value,n===slot,path);
          n++;
          return value;
        }});
        const list=Reflect.apply(fn,self,[callback]);
        assert.equal(n,5,path);
        assert.equal(list.length,1,path);
        assert.equal(list[0],received[slot],path);
        queue.push([list[0].value,active.expected[key],key+" in "+active.zone+" time zone:"]);
        filters++;
        return list;
      }});
    }
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(queue.length>0,path);
      assert.deepEqual(Array.from(args),queue.shift(),path);
      checked++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:6000}),undefined,path);
    assert.deepEqual([entered,started,calls,reads,filters,checked,queue.length],pair?
      [7,14,14,14,0,7,0]:[9,9,9,0,18,18,0],path);
    return checked;
  } finally { for(const restore of undo) restore(); }
}
