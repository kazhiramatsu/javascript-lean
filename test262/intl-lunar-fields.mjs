import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/chinese-calendar-dates.js","99dee450501de783ea816d5feea4869fdbca3a6c9b2212f0c4a927dbaea7ce3f"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/dangi-calendar-dates.js","9c125037bbf359376907384606c70e355726915da373df0623d0c556edd454ca"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/chinese-calendar-dates.js","7df1d424b9907c7b042a4bd378af49e62e2218fc17c06fe777fcfbd0e134054c"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/dangi-calendar-dates.js","18b0f313e9a7b012f37fa4a6de39498a66c0f8ab0736f195c8d24c860e133cbb"]
]);
const [chineseSpan,dangiSpan,chinese,dangi]=files.keys();
const lane=path=>path===dangi?"intlLunarFieldsTemporal":"intlLunarFields";
export const intlLunarFieldsSite=path=>files.has(path)&&path!==dangi;
export const intlLunarFieldsTemporalSite=path=>path===dangi;

export function intlLunarFieldsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,lane(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],path===dangi?["Temporal"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlLunarFieldsTemporalMetadata=intlLunarFieldsMetadata;

const midnight=s=>Date.parse(s+"T00:00Z");
function firstDay(y,month,anchor) {
  const iso=y+"-01-01T00:00Z";
  const day=(Date.parse(iso)-midnight(anchor))/86400000+1;
  assert.ok(Number.isInteger(day)&&day>=1&&day<=29);
  return {iso,anchor,fields:{relatedYear:y-1,month,day}};
}
function plan(path) {
  assert.ok(files.has(path),path);
  const calendar=path===chineseSpan||path===chinese?"chinese":"dangi";
  const range=path===chineseSpan||path===dangiSpan;
  const recent=firstDay(2000,11,"1999-12-08");
  const old=firstDay(1900,12,"1900-01-01");
  const future=calendar==="chinese"?firstDay(2100,11,"2099-12-12"):firstDay(2050,12,"2049-12-25");
  const list=range?[[recent,old],[old,future]]:[[recent],[old],[future]];
  return {calendar,locale:"en-US-u-ca-"+calendar,range,list};
}
const data=value=>({value,enumerable:true,writable:true,configurable:true});

function block(fields,source) {
  const item=(type,v)=>({type,value:String(v),...(source?{source}:{})});
  return [item("month",fields.month),item("literal","/"),item("day",fields.day),
    item("literal","/"),item("relatedYear",fields.relatedYear)];
}
function expected(group) {
  if(group.length===1) return block(group[0].fields);
  return [...block(group[0].fields,"startRange"),{type:"literal",value:"\u2009–\u2009",source:"shared"},
    ...block(group[1].fields,"endRange")];
}
function shape(ctx,xs,target,path) {
  assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
  assert.equal(xs.length,target.length,path);
  assert.deepEqual(Reflect.ownKeys(xs),target.map((_,i)=>String(i)).concat("length"),path);
  for(let i=0;i<target.length;i++) {
    const x=xs[i],ref=target[i];
    assert.deepEqual(Object.getOwnPropertyDescriptor(xs,i),data(x),path);
    assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(x),Object.keys(ref),path);
    for(const k of Object.keys(ref)) assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),data(ref[k]),path);
  }
}
function resolved(fmt,c,path) {
  const o=fmt.resolvedOptions();
  assert.deepEqual([o.calendar,o.timeZone,o.numberingSystem],[c,"UTC","latn"],path);
}
export function preflightIntlLunarFields(ctx,path) {
  const {calendar,locale,range,list}=plan(path);
  const f=new ctx.Intl.DateTimeFormat(locale,{timeZone:"UTC"});
  resolved(f,calendar,path);
  for(const group of list) {
    for(const ref of group) {
      shape(ctx,f.formatToParts(midnight(ref.anchor)),block({...ref.fields,day:1}),path);
    }
    const xs=range?f.formatRangeToParts(...group.map(e=>Date.parse(e.iso))):
      f.formatToParts(Date.parse(group[0].iso));
    shape(ctx,xs,expected(group),path);
  }
  if(path===dangi) assert.equal(new ctx.Temporal.PlainDate(1,1,1,calendar).year,0,path);
}

export function observeIntlLunarFields(row,script,ctx) {
  const {path}=row;
  intlLunarFieldsMetadata(row,lane(path));
  preflightIntlLunarFields(ctx,path);
  const {calendar,locale,range,list}=plan(path);
  const fp=ctx.Intl.DateTimeFormat.prototype, undo=[];
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  const fresh=new Set(),dates=[],queue=[];
  let formatter,output,entries,active,point,at=0,side=0,position=0,visits=0;
  let yearReads=0,conversions=0,hits=0,pulls=0,closed=0,checks=0;
  const check=(kind,fn,self,args)=>{
    const item=queue.shift();
    assert.ok(item,path);
    assert.equal(kind,item[0],path);
    const values=item[1];
    assert.equal(args.length,values.length,path);
    for(let i=0;i<values.length;i++) assert.equal(args[i],values[i],path);
    checks++;
    return Reflect.apply(fn,self,args);
  };
  try {
    if(path===dangi) {
      const proto=ctx.Temporal.PlainDate.prototype;
      const desc=Object.getOwnPropertyDescriptor(proto,"year");
      const get=new Proxy(desc.get,{apply(fn,self,args) {
        assert.equal(self,point,path);
        assert.equal(args.length,0,path);
        assert.equal(yearReads++,0,path);
        const n=Reflect.apply(fn,self,args);
        assert.equal(n,0,path);
        return n;
      }});
      Object.defineProperty(proto,"year",{...desc,get});
      undo.unshift(()=>Object.defineProperty(proto,"year",desc));
      hook(ctx.Temporal,"PlainDate",{construct(fn,args,target) {
        assert.equal(target,ctx.Temporal.PlainDate,path);
        assert.equal(point,undefined,path);
        assert.deepEqual(Array.from(args),[1,1,1,calendar],path);
        point=Reflect.construct(fn,args,target);
        return point;
      }});
    }
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(yearReads,path===dangi?1:0,path);
      assert.equal(target,ctx.Date,path);
      assert.ok(at<list.length&&dates.length<list[at].length,path);
      const {iso}=list[at][dates.length];
      assert.deepEqual(Array.from(args),[iso],path);
      const date=Reflect.construct(fn,args,target);
      assert.equal(date.getTime(),Date.parse(iso),path);
      dates.push(date);
      return date;
    }});
    for(const name of [ctx.Symbol.toPrimitive,"valueOf"]) hook(ctx.Date.prototype,name,{apply(fn,self,args) {
      assert.equal(self,dates[Math.floor(conversions/2)],path);
      const hint=conversions%2===0;
      assert.equal(name,hint?ctx.Symbol.toPrimitive:"valueOf",path);
      assert.deepEqual(Array.from(args),hint?["number"]:[],path);
      conversions++;
      const ms=Reflect.apply(fn,self,args);
      assert.equal(ms,self.getTime(),path);
      return ms;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(formatter,undefined,path);
      assert.equal(dates.length,list[at].length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],locale,path);
      const probe=checkedDateOptions(ctx,path,args[1],{timeZone:"UTC"});
      formatter=Reflect.construct(fn,[locale,probe.proxy],target);
      probe.at(dateOptionKeys.length);
      resolved(formatter,calendar,path);
      return formatter;
    }});
    hook(fp,range?"formatRangeToParts":"formatToParts",{apply(fn,self,args) {
      assert.equal(self,formatter,path);
      assert.equal(output,undefined,path);
      assert.equal(args.length,list[at].length,path);
      for(let i=0;i<args.length;i++) assert.equal(args[i],dates[i],path);
      output=Reflect.apply(fn,self,args);
      assert.equal(conversions,2*dates.length,path);
      shape(ctx,output,expected(list[at]),path);
      for(let i=0;i<output.length;i++) {
        assert.ok(!fresh.has(output[i]),path);
        fresh.add(output[i]);
      }
      return output;
    }});
    hook(ctx.Object,"entries",{apply(fn,self,args) {
      assert.ok(output,path);
      assert.equal(entries,undefined,path);
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      const {fields}=list[at][side],obj=args[0];
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(obj),Object.keys(fields),path);
      for(const k of Object.keys(fields)) assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),data(fields[k]),path);
      entries=Reflect.apply(fn,self,args);
      assert.equal(entries.length,3,path);
      assert.equal(Object.getPrototypeOf(entries),ctx.Array.prototype,path);
      for(let i=0;i<3;i++) {
        const k=Object.keys(fields)[i],p=entries[i];
        assert.equal(Object.getPrototypeOf(p),ctx.Array.prototype,path);
        assert.equal(p.length,2,path);
        assert.equal(p[0],k,path);
        assert.equal(p[1],fields[k],path);
      }
      return entries;
    }});
    hook(ctx.Array.prototype,ctx.Symbol.iterator,{apply(fn,self,args) {
      const raw=Reflect.apply(fn,self,args);
      if(!entries||self!==entries&&self!==active) return raw;
      assert.equal(args.length,0,path);
      const outer=self===entries;
      let count=0;
      return new Proxy(raw,{get(target,k) {
        if(k==="return") {
          assert.equal(outer,false,path);
          assert.equal(count,2,path);
          assert.equal(Reflect.get(target,k),undefined,path);
          closed++;
          return undefined;
        }
        assert.equal(k,"next",path);
        const next=Reflect.get(target,k);
        return function(...xs) {
          assert.equal(xs.length,0,path);
          const i=count++,step=Reflect.apply(next,target,[]);
          assert.equal(step.done,outer&&i===3,path);
          assert.equal(step.value,self[i],path);
          pulls++;
          if(outer) {
            assert.equal(queue.length,0,path);
            assert.equal(position,i,path);
            if(!step.done) active=step.value;
            else {
              entries=active=undefined;
              position=0;
              if(++side===list[at].length) {
                side=0;
                at++;
                conversions=0;
                dates.length=0;
                formatter=output=undefined;
              }
            }
          }
          return step;
        };
      }});
    }});
    hook(ctx.Array.prototype,"find",{apply(fn,self,args) {
      if(self!==output) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      assert.equal(active,entries[position++],path);
      const [key,want]=[active[0],active[1]];
      const start=range&&side===1?6:0;
      const slot=start+{month:0,day:2,relatedYear:4}[key];
      let seen=0;
      const predicate=new Proxy(args[0],{apply(callback,that,a) {
        const i=seen++;
        assert.equal(a.length,3,path);
        assert.equal(a[0],self[i],path);
        assert.equal(a[1],i,path);
        assert.equal(a[2],self,path);
        const yes=Reflect.apply(callback,that,a);
        assert.equal(yes,i===slot,path);
        visits++;
        return yes;
      }});
      const result=Reflect.apply(fn,self,[predicate]);
      assert.equal(seen,slot+1,path);
      assert.equal(result,self[slot],path);
      assert.equal(result.value,String(want),path);
      const label=key+" component of "+list[at][side].iso+" formatted in "+calendar;
      queue.push(["notSameValue",[result,undefined,label+" is missing"]],
        ["sameValue",["string","string",label+" is not a string"]],
        ["assert",[true,label+" has unexpected value"]]);
      hits++;
      return result;
    }});
    for(const kind of ["sameValue","notSameValue"]) hook(ctx.assert,kind,{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      return check(kind,fn,self,args);
    }});
    hook(ctx,"assert",{apply(fn,self,args){return check("assert",fn,self,args);}});
    assert.equal(script.runInContext(ctx,{timeout:6000}),undefined,path);
    const count=range?4:3;
    assert.deepEqual([at,side,position,queue.length,hits,pulls,closed,visits,checks],
      [list.length,0,0,0,count*3,count*10,count*3,range?72:27,count*9],path);
    return checks;
  } finally { for(const restore of undo) restore(); }
}
