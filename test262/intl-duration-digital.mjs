import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDurationBag} from "./intl-duration-reject.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/digital-style-with-hours-display-auto-with-zero-hour.js","5fcdbe06cd4dadf1777971572cbaed86c1f09fe7151193aacadf1c38dd0a30a7"],
  ["test/intl402/DurationFormat/prototype/format/style-digital-fractionalDigits-en.js","0103698d170d4ad3a7757343e6c75d4928b86edb1b253a2c6be686eff4659274"],
  ["test/intl402/DurationFormat/prototype/format/style-digital-fractionalDigits-undefined-en.js","4c782a0b69a7eca7ff2fc2498b2f9a33121f0bcdc69020cd8041babc4ccee9b9"],
  ["test/intl402/DurationFormat/prototype/format/style-digital-large-hms-values.js","369b41cdb62710422d72e46a6c30db32f9b5a5d439698dc155ea94842ca89935"],
  ["test/intl402/DurationFormat/prototype/format/style-digital-largenumber-en.js","1500990b9f6eedafc84815637ae7e9d9bc024d69046af1fccc32df846f3c0644"]
]);
export const intlDurationSeparatorSite=path=>path==="test/intl402/DurationFormat/prototype/format/digital-style-with-hours-display-auto-with-zero-hour.js";
export const intlDurationDigitalSite=path=>files.has(path)&&!intlDurationSeparatorSite(path);
export function intlDurationSeparatorMetadata(row,profile) {
  assert.ok(intlDurationSeparatorSite(row.path),row.path);
  checked(row,profile,"intlDurationSeparator");
}
export function intlDurationDigitalMetadata(row,profile) {
  assert.ok(intlDurationDigitalSite(row.path),row.path);
  checked(row,profile,"intlDurationDigital");
}
function checked(row,profile,expected) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,expected,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const allGets=["localeMatcher","numberingSystem","style",
  ...units.flatMap(k=>[k,k+"Display"]),"fractionalDigits"];

function itinerary(path) {
  assert.ok(files.has(path),path);
  const style="digital", digital={style};
  if(path.endsWith("/digital-style-with-hours-display-auto-with-zero-hour.js")) {
    const args=[
      [{hours:0,minutes:0,seconds:2},"00:02"],
      [{hours:0,minutes:1,seconds:2},"01:02"],
      [{days:1,hours:0,minutes:1,seconds:2},"1 day, 01:02"],
      [{minutes:0,seconds:2},"00:02"],
      [{minutes:1,seconds:2},"01:02"],
      [{days:1,minutes:1,seconds:2},"1 day, 01:02"],
      [{hours:0,minutes:-1,seconds:-2},"-01:02"],
      [{hours:0,minutes:-1,seconds:-2},"-01:02"],
      [{days:-1,hours:0,minutes:-1,seconds:-2},"-1 day, 01:02"]
    ];
    return {opts:[{style,hoursDisplay:"auto"}],json:true,
      rows:args.map(([a,s])=>[a,s,"Duration is "+JSON.stringify(a)])};
  }
  const hms={hours:1,minutes:22,seconds:33}, ms={...hms,milliseconds:111};
  const us={...ms,microseconds:222}, ns={...us,nanoseconds:333};
  if(path.endsWith("/style-digital-fractionalDigits-en.js")) {
    const digits=[0,3,4,6,8,9];
    return {opts:digits.map(fractionalDigits=>({style,fractionalDigits})),
      rows:digits.map(n=>[ns,"1:22:33"+(n?"."+"111222333".slice(0,n):""),
        "format output with"+(n?" sub-second digits and fractionalDigits: "+n:"out sub-second digits")+
          " using digital style option"])};
  }
  if(path.endsWith("/style-digital-fractionalDigits-undefined-en.js")) {
    const five={hours:2,minutes:30,seconds:10,milliseconds:111,microseconds:220};
    const seven={...five,nanoseconds:300};
    return {opts:[{style,fractionalDigits:undefined}],rows:[
      [ns,"1:22:33.111222333","nanosecond"],[us,"1:22:33.111222","microsecond"],
      [ms,"1:22:33.111","millisecond"],[hms,"1:22:33","no subsecond"],
      [five,"2:30:10.11122","five subsecond"],[seven,"2:30:10.1112203","seven subsecond"]
    ].map(([a,s,k])=>[a,s,"format output with "+k+
      " digits and fractionalDigits: undefined using digital style option"])};
  }
  if(path.endsWith("/style-digital-large-hms-values.js"))
    return {opts:[digital],rows:[[{hours:1234,minutes:1234567,seconds:12345678},
      "1234:1234567:12345678","failed to suppress grouping separator using digital style"]]};
  const no="format in digit set useGrouping to false";
  const both="useGrouping set to false applies to time units but not days";
  return {opts:[digital],rows:[
    [{hours:1234567,minutes:20,seconds:45},"1234567:20:45",no],
    [{hours:12,minutes:1234567,seconds:20},"12:1234567:20",no],
    [{hours:12,minutes:34,seconds:1234567},"12:34:1234567",no],
    [{hours:12,minutes:34,seconds:56,milliseconds:1234567},"12:34:1290.567",no],
    [{days:1234567,hours:3,minutes:20,seconds:45},"1,234,567 days, 3:20:45",both],
    [{days:1234567,hours:2345678,minutes:3456789,seconds:4567890},
      "1,234,567 days, 2345678:3456789:4567890",both]
  ]};
}

export const intlDurationDigitalCount=path=>itinerary(path).rows.length;

function resolution(df,config,path) {
  const r=df.resolvedOptions();
  assert.deepEqual([r.locale,r.numberingSystem,r.style,r.hours,r.hoursDisplay,r.minutes,
    r.minutesDisplay,r.seconds,r.secondsDisplay,r.fractionalDigits],
    ["en","latn","digital","numeric",config.hoursDisplay??"always",
      "2-digit","always","2-digit","always",config.fractionalDigits],path);
  assert.equal(Object.hasOwn(r,"fractionalDigits"),config.fractionalDigits!==undefined,path);
}

export function preflightIntlDurationDigital(ctx,path) {
  const {rows,opts}=itinerary(path);
  for(const config of opts) {
    const df=new ctx.Intl.DurationFormat("en",config);
    resolution(df,config,path);
    const probe=df.formatToParts({hours:8,minutes:6,seconds:5});
    assert.deepEqual(Array.from(probe).filter(x=>x.type==="literal").map(x=>x.value),[":",":"],path);
  }
  const nf=new ctx.Intl.NumberFormat("en");
  assert.deepEqual([nf.resolvedOptions().locale,nf.resolvedOptions().numberingSystem],["en","latn"],path);
  assert.equal(nf.format(-987654320.1),"-987,654,320.1",path);
  if(rows.some(([item])=>item.days)) {
    const day=new ctx.Intl.NumberFormat("en",{style:"unit",unit:"day",unitDisplay:"short"});
    assert.deepEqual([1,2,-1,4321].map(n=>day.format(n)),["1 day","2 days","-1 day","4,321 days"],path);
    assert.equal(new ctx.Intl.ListFormat("en",{style:"short",type:"unit"}).format(["X","Y"]),"X, Y",path);
  }
  return true;
}

const separatorObserved="1 day:01:02";
function stopsAtSeparator(ctx,script,path) {
  const [,expected,label]=itinerary(path).rows[2];
  assert.equal(expected,"1 day, 01:02",path);
  const message=label+' Expected SameValue(«"'+separatorObserved+'"», «"'+expected+'"») to be true';
  assert.throws(()=>script.runInContext(ctx,{timeout:3000}),e=>
    Object.getPrototypeOf(e)===ctx.Test262Error.prototype && e.message===message,path);
}

export function observeIntlDurationSeparator(script,path,fresh) {
  assert.ok(intlDurationSeparatorSite(path),path);
  const original=fresh();
  preflightIntlDurationDigital(original,path);
  stopsAtSeparator(original,script,path);
  return traceIntlDurationDigital(fresh(),script,path);
}

// The untouched original is run separately. In this second realm every getter, receiver,
// repeated argument, diagnostic message, assertion position and terminal value is checked.
export function traceIntlDurationDigital(ctx,script,path) {
  const {opts,rows,json}=itinerary(path);
  const undo=[],instances=[],bags=new Set(),actors=new Map(),DF=ctx.Intl.DurationFormat;
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  let phase="construct",next=0,actual,arg;
  try {
    hook(ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"construct",path);
        assert.equal(target,ctx.Intl.DurationFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"en",path);
        const config=opts[instances.length],bag=args[1],reads=[];
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.ok(!bags.has(bag),path);
        bags.add(bag);
        assert.deepEqual(Reflect.ownKeys(bag),Object.keys(config),path);
        for(const [k,value] of Object.entries(config))
          assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),
            {value,writable:true,enumerable:true,configurable:true},path);
        const proxy=new Proxy(bag,{get(o,k,r) { reads.push(k); return Reflect.get(o,k,r); }});
        const df=Reflect.construct(fn,["en",proxy],target);
        assert.deepEqual(reads,allGets,path);
        assert.equal(Object.getPrototypeOf(df),DF.prototype,path);
        assert.ok(!instances.includes(df),path);
        resolution(df,config,path);
        instances.push(df);
        if(instances.length===opts.length) phase="format";
        return df;
      }
    });
    hook(DF.prototype,"format",{
      apply(fn,self,args) {
        assert.equal(phase,"format",path);
        assert.equal(self,instances[opts.length===1?0:next],path);
        assert.equal(args.length,1,path);
        arg=args[0];
        const [input,expected]=rows[next];
        if(actors.has(input)) assert.equal(arg,actors.get(input),path);
        else {
          assert.ok(!bags.has(arg),path);
          bags.add(arg);
          actors.set(input,arg);
        }
        const observe=watchDurationBag(ctx,path,arg,input);
        actual=Reflect.apply(fn,self,[observe.proxy]);
        observe.readThrough();
        assert.equal(actual,intlDurationSeparatorSite(path)&&next===2?separatorObserved:expected,path);
        phase=json?"json":"assert";
        return actual;
      }
    });
    if(json) hook(ctx.JSON,"stringify",{
      apply(fn,self,args) {
        // The assertion helper quotes both strings when constructing Test262Error.
        if(phase==="quote actual" || phase==="quote expected") {
          const x=phase==="quote actual"?separatorObserved:rows[2][1];
          assert.equal(self,ctx.JSON,path);
          assert.deepEqual(Array.from(args),[x],path);
          const quoted=Reflect.apply(fn,self,args);
          assert.equal(quoted,JSON.stringify(x),path);
          phase=phase==="quote actual"?"quote expected":"third comparison";
          return quoted;
        }
        assert.equal(phase,"json",path);
        assert.equal(self,ctx.JSON,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],arg,path);
        const string=Reflect.apply(fn,self,args);
        assert.equal(string,JSON.stringify(rows[next][0]),path);
        phase="assert";
        return string;
      }
    });
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(self,ctx.assert,path);
        const [,expected,message]=rows[next];
        assert.deepEqual(Array.from(args),[actual,expected,message],path);
        if(intlDurationSeparatorSite(path)&&next===2) phase="quote actual";
        const ret=Reflect.apply(fn,self,args);
        assert.equal(ret,undefined,path);
        phase=++next===rows.length?"done":"format";
        return ret;
      }
    });
    if(intlDurationSeparatorSite(path)) {
      stopsAtSeparator(ctx,script,path);
      assert.equal(phase,"third comparison",path);
      assert.equal(next,2,path);
      return next;
    }
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"done",path);
    return next;
  } finally {
    for(const restore of undo) restore();
  }
}
