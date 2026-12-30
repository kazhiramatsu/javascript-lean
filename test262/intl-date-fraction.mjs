import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/time-clip-to-integer.js","50379bf0825047d0946f2e8a23e64dfd78f796b952b31c70e5cb9b1831b3d4df"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/argument-to-integer.js","37b81ee1b17b37cb0cc908a5e8530fa4a34ac997bbff62acb6f3f57513e4e828"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/time-clip-to-integer.js","f8b3e32bd04918f1ae30e2deacea9f75bad1df799c336e56ca67aecfd0f3a7d0"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/argument-to-integer.js","dfb11bdff03d89c905d1453ad544af08cf0bede9656c7e96ac669373b1518399"]
]);
export const intlDateFractionSite=path=>files.has(path);
function methodOf(path) {
  assert.ok(files.has(path),path);
  return path.split("/").at(-2);
}
const pairOf=path=>methodOf(path).startsWith("formatRange");
const inputs=[0,-0.9,-0.5,-0.1,-Number.MIN_VALUE,-0,+0,Number.MIN_VALUE,0.1,0.5,0.9];
const display=["0","-0.9","-0.5","-0.1","-Number.MIN_VALUE","-0","+0","Number.MIN_VALUE",
  "0.1","0.5","0.9"];
export function intlDateFractionMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateFraction",path);
  assert.equal(row.sha256,files.get(path),path);
  const features=pairOf(path)?["Intl.DateTimeFormat-formatRange"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
export function preflightIntlDateFraction(ctx,path) {
  const method=methodOf(path);
  const d=Object.getOwnPropertyDescriptor(ctx.Intl.DateTimeFormat.prototype,method);
  assert.equal(typeof (method==="format"?d.get:d.value),"function",path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.Number,"MIN_VALUE"),
    {value:Number.MIN_VALUE,writable:false,configurable:false,enumerable:false},path);
  return inputs.length-1;
}
const field=value=>({value,enumerable:true,writable:true,configurable:true});
function view(ctx,path,pair,result,objects) {
  assert.ok(Array.isArray(result)&&!objects.has(result),path);
  assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
  assert.ok(result.length>0,path);
  objects.add(result);
  const keys=pair?["type","value","source"]:["type","value"];
  const rows=[];
  for(let i=0;i<result.length;i++) {
    const entry=result[i];
    assert.equal(Object.getPrototypeOf(entry),ctx.Object.prototype,path);
    assert.ok(!objects.has(entry),path);
    objects.add(entry);
    assert.deepEqual(Reflect.ownKeys(entry),keys,path);
    const row={};
    for(const key of keys) {
      row[key]=entry[key];
      assert.equal(typeof entry[key],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(entry,key),field(entry[key]),path);
    }
    if(pair) assert.ok(["shared","startRange","endRange"].includes(row.source),path);
    rows.push(row);
  }
  return rows;
}

export function traceIntlDateFraction(ctx,script,path) {
  const count=preflightIntlDateFraction(ctx,path);
  const DF=ctx.Intl.DateTimeFormat,method=methodOf(path),pair=pairOf(path);
  const parts=method.endsWith("ToParts"),zip=parts&&pair;
  const undo=[],objects=new Set(),queue=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let dtf,now,baseline,calls=0,checked=0;
  function invoke(fn,self,args) {
    assert.equal(self,dtf,path);
    assert.equal(args.length,pair?2:1,path);
    assert.equal(queue.length,0,path);
    assert.ok(calls<inputs.length,path);
    assert.ok(Object.is(args[0],inputs[calls]),path);
    if(pair) {
      assert.ok(Number.isSafeInteger(now),path);
      assert.equal(args[1],now,path);
    }
    const result=Reflect.apply(fn,self,args);
    const current=parts?view(ctx,path,pair,result,objects):result;
    if(!parts) assert.equal(typeof current,"string",path);
    if(calls===0) {
      baseline=current;
    } else {
      assert.deepEqual(current,baseline,path);
      const message=method+"("+display[calls]+")";
      if(zip) {
        queue.push([current.length,baseline.length]);
        for(let i=0;i<current.length;i++) {
          for(const k of ["type","value","source"]) {
            queue.push([current[i][k],baseline[i][k],message+": "+k+" for entry "+i]);
          }
        }
      } else {
        const render=rows=>parts?rows.map(row=>row.value).join(""):rows;
        queue.push([render(current),render(baseline),message]);
      }
    }
    calls++;
    return result;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(dtf,undefined,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      const opts=args[1],keys=["hour","minute","second"];
      assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(opts),keys,path);
      for(const k of keys)
        assert.deepEqual(Object.getOwnPropertyDescriptor(opts,k),field("numeric"),path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      return dtf;
    }});
    hook(ctx.Date,"now",{apply(fn,self,args) {
      assert.ok(pair&&dtf,path);
      assert.equal(calls,0,path);
      assert.equal(now,undefined,path);
      assert.equal(self,ctx.Date,path);
      assert.equal(args.length,0,path);
      now=Reflect.apply(fn,self,args);
      assert.ok(Number.isSafeInteger(now)&&Math.abs(now)<=8640000000000000,path);
      return now;
    }});
    watchDateMethod(undo,DF,method,()=>dtf,invoke,path);
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(queue.length>0,path);
      assert.deepEqual(Array.from(args),queue.shift(),path);
      const out=Reflect.apply(fn,self,args);
      checked++;
      return out;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(calls,inputs.length,path);
    assert.equal(queue.length,0,path);
    assert.equal(checked,count*(zip?1+3*baseline.length:1),path);
    return calls-1;
  } finally {
    for(const restore of undo) restore();
  }
}
