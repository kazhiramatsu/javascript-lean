import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {dateOptionKeys,checkedDateOptions} from "./intl-date-offset.mjs";
const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/offset-timezone-basic.js","f31af34e88fc6d4fc483f1eb5141d9bd01dd279a2bb2cc73b0de6295e3f1fe70"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/offset-timezone-change.js","89f119b8e283ec4fd58e194fcfb6880a80233694fb150badac6f277d04c2704b"]
]);
export const intlDateZoneSite=path=>files.has(path);
export function intlDateZoneMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateZone",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function zone(raw,path) {
  const hit=/^([+-])([0-9]{2})(?::?([0-9]{2}))?$/.exec(raw);
  assert.ok(hit,path);
  const [,s,h,m="00"]=hit;
  assert.ok(+h<24&&+m<60,path);
  return (h==="00"&&m==="00"?"+":s)+h+":"+m;
}

export function traceIntlDateZone(ctx,script,path) {
  assert.ok(files.has(path),path);
  const table=path.endsWith("/offset-timezone-change.js");
  const count=table?17:12, undo=[], seen=new Set(), proto=ctx.Intl.DateTimeFormat.prototype;
  let index=0, phase=table?"keys":"loop", labels, list, record, active, resolved;
  function fresh(obj,parent) {
    assert.equal(Object.getPrototypeOf(obj),parent,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  try {
    hookNumberUnit(undo,ctx.Object,"keys",{
      apply(fn,self,args) {
        assert.equal(phase,"keys",path);
        assert.equal(args.length,1,path);
        assert.equal(self,ctx.Object,path);
        record=args[0];
        fresh(record,ctx.Object.prototype);
        const names=Reflect.ownKeys(record);
        assert.equal(names.length,count,path);
        for(const key of names)
          assert.deepEqual(Object.getOwnPropertyDescriptor(record,key),{
            value:zone(key,path),writable:true,configurable:true,enumerable:true
          },path);
        labels=Reflect.apply(fn,self,args);
        assert.deepEqual(Array.from(labels),names,path);
        phase="loop";
        return labels;
      }
    },path);
    hookNumberUnit(undo,ctx.Array.prototype,"forEach",{
      apply(fn,self,args) {
        assert.equal(phase,"loop",path);
        if(table) assert.equal(self,labels,path);
        fresh(self,ctx.Array.prototype);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"function",path);
        list=Array.from(self);
        assert.equal(list.length,count,path);
        phase="call";
        const out=Reflect.apply(fn,self,args);
        assert.equal(index,count,path);
        assert.equal(phase,"call",path);
        assert.deepEqual(Array.from(self),list,path);
        phase="done";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"call",path);
        assert.ok(index<count,path);
        assert.equal(target,ctx.Intl.DateTimeFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],undefined,path);
        fresh(args[1],ctx.Object.prototype);
        const bag=checkedDateOptions(ctx,path,args[1],{timeZone:list[index]});
        phase="construct";
        active=Reflect.construct(fn,[undefined,bag.proxy],target);
        bag.at(dateOptionKeys.length);
        fresh(active,proto);
        phase="resolve";
        return active;
      }
    },path);
    hookNumberUnit(undo,proto,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(phase,"resolve",path);
        assert.equal(self,active,path);
        assert.equal(args.length,0,path);
        resolved=Reflect.apply(fn,self,args);
        fresh(resolved,ctx.Object.prototype);
        assert.deepEqual(Object.getOwnPropertyDescriptor(resolved,"timeZone"),{
          value:zone(list[index],path),writable:true,enumerable:true,configurable:true
        },path);
        phase="assert";
        return resolved;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        const raw=list[index];
        const expected=table?record[raw]:raw.length===3?raw+":00":raw;
        assert.deepEqual(Array.from(args),[resolved.timeZone,expected,raw],path);
        assert.equal(expected,zone(raw,path),path);
        const out=Reflect.apply(fn,self,args);
        index++; phase="call"; return out;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(phase,"done",path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
