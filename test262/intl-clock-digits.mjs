import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/numbering-system.js","7e9691cc92ffd7dcdd014046ab5ebea4ecffd8da608cc239689ebd481e9decb9"]
]);
export const intlClockDigitsSite=path=>files.has(path);
export function intlClockDigitsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlClockDigits",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const systems=[
  ["en-US","latn","0123456789","."],
  ["en-US-u-nu-arab","arab","٠١٢٣٤٥٦٧٨٩","٫"],
  ["en-US-u-nu-deva","deva","०१२३४५६७८९","."],
  ["en-US-u-nu-hanidec","hanidec","〇一二三四五六七八九","."]
];
const full=w=>({hour:w,minute:w,second:w});
const configurations=[full("numeric"),{...full("numeric"),fractionalSecondDigits:3},
  full("2-digit"),{second:"numeric"}];
const notes=["without fractionalSecondDigits","with fractionalSecondDigits",
  "all time units in 2-digit","one numeric-styled unit"];
const fields=[2024,0,1,2,35,6,789],ms=Date.UTC(...fields);
function spelling(i,j) {
  const [,,digits,mark]=systems[i];
  return ["2:35:06 AM","2:35:06.789 AM","02:35:06 AM","6"][j]
    .replace(".",mark).replace(/[0-9]/g,d=>digits[d]);
}

function inspect(path,df,i,j) {
  const r=df.resolvedOptions();
  assert.deepEqual([r.locale,r.numberingSystem,r.calendar,r.timeZone],
    [systems[i][0],systems[i][1],"gregory","UTC"],path);
  if(j!==3) assert.equal(r.hourCycle,"h12",path);
  const expected=spelling(i,j);
  assert.equal(df.format(ms),expected,path);
  const actual=Array.from(df.formatToParts(ms));
  assert.deepEqual(actual.map(p=>p.type),j===3?["second"]:
    ["hour","literal","minute","literal","second",...(j===1?["literal","fractionalSecond"]:[]),
      "literal","dayPeriod"],path);
  const joined=actual.map(p=>p.type==="literal"?p.value.replaceAll("\u202f"," "):p.value).join("");
  assert.equal(joined,expected,path);
}

export function preflightIntlClockDigits(ctx,path) {
  assert.ok(files.has(path),path);
  for(let i=0;i<4;i++) for(let j=0;j<4;j++)
    inspect(path,new ctx.Intl.DateTimeFormat(systems[i][0],configurations[j]),i,j);
}

export function observeIntlClockDigits(row,script,ctx) {
  const {path}=row;
  intlClockDigitsMetadata(row,"intlClockDigits");
  preflightIntlClockDigits(ctx,path);
  const undo=[],seen=new Set(),visited=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const fp=ctx.Intl.DateTimeFormat.prototype;
  const desc=Object.getOwnPropertyDescriptor(fp,"format");
  let date,rows,current,called=0,gets=0,calls=0,hits=0,assertions=0,conversions=0;
  try {
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(target,ctx.Date,path);
      assert.equal(date,undefined,path);
      assert.deepEqual(Array.from(args),fields,path);
      date=Reflect.construct(fn,args,target);
      assert.equal(date.getTime(),ms,path);
      return date;
    }});
    for(const k of [ctx.Symbol.toPrimitive,"valueOf"]) hook(ctx.Date.prototype,k,{apply(fn,self,args) {
      assert.equal(self,date,path);
      assert.equal(k,conversions%2===0?ctx.Symbol.toPrimitive:"valueOf",path);
      assert.deepEqual(Array.from(args),conversions%2===0?["number"]:[],path);
      conversions++;
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,ms,path);
      return result;
    }});
    hook(ctx.Array.prototype,ctx.Symbol.iterator,{apply(fn,self,args) {
      const raw=Reflect.apply(fn,self,args);
      if(!date||Object.getPrototypeOf(self)!==ctx.Array.prototype) return raw;
      const outer=rows===undefined&&self.length===4&&Array.isArray(self[0])&&self[0][0]==="en-US";
      if(outer) rows=self;
      const i=visited.length-1;
      if(!outer&&(!rows||rows[i]!==self)) return raw;
      assert.equal(args.length,0,path);
      assert.equal(self.length,outer?4:5,path);
      const trace={pulls:0,close:0};
      visited.push(trace);
      return new Proxy(raw,{get(target,key) {
        if(key==="return") {
          assert.equal(outer,false,path);
          assert.equal(trace.pulls,5,path);
          assert.equal(Reflect.get(target,key),undefined,path);
          trace.close++;
          return undefined;
        }
        assert.equal(key,"next",path);
        const next=Reflect.get(target,key);
        return function(...values) {
          assert.equal(values.length,0,path);
          const n=trace.pulls++,step=Reflect.apply(next,target,[]);
          assert.equal(step.done,outer&&n===4,path);
          assert.equal(step.value,self[n],path);
          if(!outer&&n===0) assert.equal(step.value,systems[i][0],path);
          return step;
        };
      }});
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      const i=Math.floor(called/4),j=called%4;
      assert.equal(args.length,2,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(visited.length,i+2,path);
      assert.equal(args[0],systems[i][0],path);
      assert.equal(visited[i+1].close,1,path);
      assert.equal(calls,called,path);
      const audit=checkedDateOptions(ctx,path,args[1],configurations[j]);
      current=Reflect.construct(fn,[args[0],audit.proxy],target);
      audit.at(dateOptionKeys.length);
      assert.ok(!seen.has(current),path);
      seen.add(current);
      called++;
      return current;
    }});
    const get=new Proxy(desc.get,{apply(fn,self,args) {
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      assert.equal(++gets,called,path);
      return new Proxy(Reflect.apply(fn,self,args),{apply(target,receiver,values) {
        assert.equal(receiver,current,path);
        assert.equal(values.length,1,path);
        assert.equal(values[0],date,path);
        const text=Reflect.apply(target,receiver,values);
        assert.equal(text,spelling(Math.floor(calls/4),calls%4),path);
        assert.equal(++calls,called,path);
        return text;
      }});
    }});
    Object.defineProperty(fp,"format",{...desc,get});
    undo.unshift(()=>Object.defineProperty(fp,"format",desc));
    hook(ctx.String.prototype,"includes",{apply(fn,self,args) {
      const i=Math.floor(hits/4),j=hits%4;
      assert.equal(calls,(i+1)*4,path);
      assert.equal(self,spelling(i,j),path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],rows[i][j+1],path);
      assert.ok(args[0].length>0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      hits++;
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const i=Math.floor(assertions/4),j=assertions%4;
      assert.equal(self,ctx.assert,path);
      assert.equal(hits,assertions+1,path);
      assert.deepEqual(Array.from(args),[true,true,systems[i][0]+": display "+notes[j]],path);
      assertions++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:6500}),undefined,path);
    assert.deepEqual(visited,[{pulls:5,close:0},...systems.map(()=>({pulls:5,close:1}))],path);
    assert.deepEqual([called,gets,calls,hits,assertions,conversions],[16,16,16,16,16,32],path);
    return assertions;
  } finally { for(const restore of undo) restore(); }
}
