import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-options-dateStyle-valid.js","46e37590646d15cb6b883096fde40cc544fd1f87fec2b532e4983da0fdbffe8a"],
  ["test/intl402/DateTimeFormat/constructor-options-timeStyle-valid.js","f5bb39e144a3e465177a05a85d48cef811819dc9ba2bf0bf9c1eeafdb0883daa"],
  ["test/intl402/DateTimeFormat/constructor-options-dayPeriod-valid.js","c4b769f097f055edc09434a8cd98249001fa645523ab4c8e0b4ddaa4dd594752"],
  ["test/intl402/DateTimeFormat/constructor-options-fractionalSecondDigits-valid.js","9130c81556bc17307f27aed24e0887b261c240c5a596215df4da2d221534402b"],
  ["test/intl402/DateTimeFormat/constructor-options-timeZoneName-valid.js","57224b399f6ffc932b0dce3b4b9f88b1d8db49904b7cfe3f7490e230497ff5ff"]
]);
const plans=new Map([
  ["dateStyle",["datetimestyle",7,true]],
  ["timeStyle",["datetimestyle",7,true]],
  ["dayPeriod",["dayPeriod",6,false]],
  ["fractionalSecondDigits",["fractionalSecondDigits",11,false]],
  ["timeZoneName",["extend-timezonename",6,false]]
]);

function keyOf(path) {
  assert.ok(files.has(path),path);
  return /constructor-options-(\w+)-valid\.js$/.exec(path)[1];
}
export const intlDateStyleSite=path=>files.has(path);
export function intlDateStyleProfile(path) {
  if(!files.has(path)) return undefined;
  return plans.get(keyOf(path))[2]?"intlDateStyle":"intlDateStylePattern";
}
export function intlDateStyleMetadata(row,profile) {
  const {path}=row,k=keyOf(path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,intlDateStyleProfile(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-"+plans.get(k)[0]],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function schedule(k) {
  if(k==="timeZoneName")
    return ["short","long","shortOffset","longOffset","shortGeneric","longGeneric"]
      .map(x=>({value:x,answer:x}));
  if(k==="fractionalSecondDigits") return [
    ...[undefined,1,"1",2,"2",3,"3",2.9,"2.9",1.00001].map(value=>({
      value,answer:value===undefined?undefined:Math.floor(Number(value))
    })),{method:"toString",value:"3",answer:3}
  ];
  const period=k==="dayPeriod";
  const direct=period?[undefined,"long","short","narrow"]:[undefined,"full","long","medium","short"];
  const first=period?"narrow":"full";
  return direct.map(x=>({value:x,answer:x})).concat([
    {method:"toString",value:first,answer:first},
    {method:"valueOf",value:"long",answer:"long"}
  ]);
}

function data(value) {
  return {value,writable:true,enumerable:true,configurable:true};
}
function exact(ctx,path,k,answer,out) {
  assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(out,k),answer===undefined?undefined:data(answer),path);
  assert.equal(out[k],answer,path);
}

// Check the limited BestFit requirement using a canonical request, with
// defaults already applied, an explicit matcher, and primitive options only.
// The style cases use their direct internal slot and need no such condition.
export function preflightIntlDateStyle(ctx,path) {
  const k=keyOf(path);
  if(plans.get(k)[2]) return 0;
  const normalized=new Set(schedule(k).map(r=>r.answer));
  for(const x of normalized) {
    const options=new ctx.Object();
    options.formatMatcher="best fit";
    if(x===undefined||k==="timeZoneName")
      options.year=options.month=options.day="numeric";
    if(x!==undefined) options[k]=x;
    const out=new ctx.Intl.DateTimeFormat("en",options).resolvedOptions();
    exact(ctx,path,k,x,out);
  }
  return normalized.size;
}

function conversion(ctx,path,spec,arg,events) {
  if(!spec.method) {
    assert.equal(arg,spec.value,path);
    return arg;
  }
  const target=spec.method;
  assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(arg),target==="toString"?["toString"]:["valueOf","toString"],path);
  if(target==="valueOf") assert.deepEqual(Object.getOwnPropertyDescriptor(arg,"toString"),data(undefined),path);
  const fn=arg[target];
  assert.equal(typeof fn,"function",path);
  assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(arg,target),data(fn),path);
  const receiver=new Proxy(arg,{
    get(o,key,r) {
      assert.equal(r,receiver,path);
      events.push(key===ctx.Symbol.toPrimitive?"@@toPrimitive":String(key));
      const x=Reflect.get(o,key,r);
      if(typeof x!=="function") return x;
      const inherited=x===ctx.Object.prototype.valueOf;
      assert.ok(x===fn||inherited,path);
      return new Proxy(x,{
        apply(actual,self,args) {
          assert.equal(self,receiver,path);
          assert.equal(args.length,0,path);
          events.push(inherited?"call inherited":"call "+String(key));
          const out=Reflect.apply(actual,self,args);
          assert.equal(out,inherited?receiver:spec.value,path);
          return out;
        }
      });
    }
  });
  return receiver;
}

function route(k,spec) {
  const extra=!spec.method?[]:k==="fractionalSecondDigits"?
    ["@@toPrimitive","valueOf","call inherited","toString","call toString"]:
    spec.method==="toString"?["@@toPrimitive","toString","call toString"]:
      ["@@toPrimitive","toString","valueOf","call valueOf"];
  const result=Array.from(dateOptionKeys);
  result.splice(result.indexOf(k)+1,0,...extra);
  return result;
}

export function traceIntlDateStyle(ctx,script,path) {
  const k=keyOf(path), rows=schedule(k), hasDesc=k!=="timeZoneName";
  const [,count,direct]=plans.get(k), undo=[], seen=new Set();
  const proto=ctx.Intl.DateTimeFormat.prototype;
  assert.equal(rows.length,count,path);
  const n=preflightIntlDateStyle(ctx,path);
  assert.equal(n,direct?0:k==="timeZoneName"?6:4,path);
  let pos=0, phase="construct", active, options;
  const complete=()=>{ pos++; phase="construct"; };
  const fresh=x=>{ assert.ok(!seen.has(x),path); seen.add(x); };
  try {
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"construct",path);
        assert.equal(target,ctx.Intl.DateTimeFormat,path);
        assert.ok(pos<count,path);
        const row=rows[pos], events=[];
        assert.equal(args.length,2,path);
        assert.equal(args[0],"en",path);
        const bag=args[1];
        fresh(bag);
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(bag),[k],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),data(bag[k]),path);
        if(row.method) fresh(bag[k]);
        const arg=conversion(ctx,path,row,bag[k],events);
        const proxy=new Proxy(bag,{
          get(o,name,r) {
            events.push(name);
            const raw=Reflect.get(o,name,r);
            if(name!==k) return raw;
            assert.equal(raw,bag[k],path);
            return arg;
          }
        });
        phase="select";
        active=Reflect.construct(fn,["en",proxy],target);
        assert.equal(Object.getPrototypeOf(active),proto,path);
        fresh(active);
        assert.deepEqual(events,route(k,row),path);
        phase="resolve";
        return active;
      }
    },path);
    hookNumberUnit(undo,proto,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(phase,"resolve",path);
        assert.equal(self,active,path);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        fresh(out);
        exact(ctx,path,k,rows[pos].answer,out);
        phase="get";
        options=new Proxy(out,{
          get(o,name,r) {
            assert.equal(phase,"get",path);
            assert.equal(name,k,path);
            phase="first";
            return Reflect.get(o,name,r);
          }
        });
        return options;
      }
    },path);
    hookNumberUnit(undo,ctx.Object,"getOwnPropertyDescriptor",{
      apply(fn,self,args) {
        assert.equal(phase,"descriptor",path);
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],options,path);
        assert.equal(args[1],k,path);
        const d=Reflect.apply(fn,self,args), expected=rows[pos].answer;
        if(expected===undefined) {
          assert.equal(d,undefined,path);
          phase="second";
          return d;
        }
        fresh(d);
        assert.equal(Object.getPrototypeOf(d),ctx.Object.prototype,path);
        assert.deepEqual({...d},data(expected),path);
        phase="value";
        return new Proxy(d,{
          get(o,key,r) {
            assert.equal(phase,"value",path);
            assert.equal(key,"value",path);
            phase="second";
            return Reflect.get(o,key,r);
          }
        });
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.ok(phase==="first"||phase==="second",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],rows[pos].answer,path);
        assert.equal(args[1],rows[pos].answer,path);
        const out=Reflect.apply(fn,self,args);
        if(phase==="first"&&hasDesc) phase="descriptor";
        else complete();
        return out;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3300}),undefined,path);
    assert.equal(phase,"construct",path);
    assert.equal(pos,count,path);
    return pos;
  } finally {
    for(const restore of undo) restore();
  }
}
