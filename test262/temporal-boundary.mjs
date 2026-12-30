import assert from "node:assert/strict";
import { Script } from "node:vm";
import { civilYear, verifyDate } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(add|subtract)\/month-boundary-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
const implicit = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(add|subtract)\/month-boundary\.js$/;
export const isISOBoundary = path => implicit.test(path);
export const isBoundary = path => isISOBoundary(path) || pattern.test(path);
const lexical = (ctx,id) => new Script(id).runInContext(ctx,{timeout:1000});
const clock = [12,34,0,0,0,0];
const isoDay = (calendar,x) => {
  const {start,widths} = civilYear(calendar,x.year);
  return start + widths.slice(0,x.month-1).reduce((n,w)=>n+w,0) + x.day - 1;
};

// Month ordinals cross variable-length years. Arithmetic on an ISO
// month number would miss leap months and the short thirteenth month.
export function shifted(calendar,from,months) {
  let y=from.year, m=from.month-1+months;
  let {widths}=civilYear(calendar,y);
  while (m<0) {
    widths=civilYear(calendar,--y).widths;
    m+=widths.length;
  }
  while (m>=widths.length) {
    m-=widths.length;
    widths=civilYear(calendar,++y).widths;
  }
  return [y,m+1,Math.min(from.day,widths[m])];
}

// The reference run has already finished with no hooks installed.
// Record identities here, then consume the log in Script evaluation
// order. Calls inside TemporalHelpers are not top-level assertions.
export function observeBoundary(row,script,original,ctx) {
  const {path}=row;
  const iso = isISOBoundary(path);
  const [,family,method,calendar="iso8601"]=path.match(iso ? implicit : pattern);
  const zoned=family==="ZonedDateTime";
  const resultKind=zoned?"PlainDateTime":family;
  const direction=method==="add"?1:-1;
  const owner=ctx.Temporal[family], proto=owner.prototype;
  const durations=[], dates=[], events=[], allocated=new Map();
  const expected=[...lexical(original,"durations")];
  const initial=[...lexical(original,"dates")];
  const lunar=calendar==="chinese" || calendar==="dangi";
  assert.deepEqual(expected.map(d=>direction*d.months),lunar?[1,-1,4,-4,6,-6]:[6,-6],path);
  assert.equal(initial.length,lunar?5:1,path);

  const save = (x,kind) => {
    assert.equal(Object.getPrototypeOf(x),ctx.Temporal[kind].prototype,path);
    assert.ok(!allocated.has(x),path);
    allocated.set(x,String(x));
    return x;
  };
  const duration=ctx.Temporal.Duration;
  ctx.Temporal.Duration=new Proxy(duration,{
    construct(fn,args,target) {
      assert.equal(target,ctx.Temporal.Duration,path);
      assert.deepEqual(Array.from(args),[0,expected[durations.length].months],path);
      const x=save(Reflect.construct(fn,args,target),"Duration");
      assert.equal(String(x),String(expected[durations.length]),path);
      durations.push(x);
      return x;
    }
  });
  const record = (obj,name,tag=name) => {
    obj[name]=new Proxy(obj[name],{
      apply(fn,self,args) {
        const out=Reflect.apply(fn,self,args);
        events.push({tag,self,args,out,start:ctx.start,duration:ctx.duration});
        return out;
      }
    });
  };
  record(duration.prototype,"negated");
  record(proto,method);
  if (zoned) record(proto,"toPlainDateTime");
  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      assert.equal(durations.length,expected.length,path);
      assert.equal(events.length,0,path);
      const x=save(Reflect.apply(fn,self,args),family);
      assert.equal(String(x),String(initial[dates.length]),path);
      dates.push({x,args});
      return x;
    }
  });
  const helpers=lexical(ctx,"TemporalHelpers");
  const assertion="assert"+resultKind;
  let inHelper=false;
  helpers[assertion]=new Proxy(helpers[assertion],{
    apply(fn,self,args) {
      assert.equal(self,helpers,path);
      events.push({tag:"helper",args});
      inHelper=true;
      try { return Reflect.apply(fn,self,args); }
      finally { inHelper=false; }
    }
  });
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (!inHelper) events.push({tag:"same",args});
      return Reflect.apply(fn,self,args);
    }
  });
  script.runInContext(ctx,{timeout:2500});
  const [actualDurations,actualDates,options]=lexical(ctx,"[durations,dates,options]");
  if (iso) assert.equal(lexical(ctx,"typeof calendar"),"undefined",path);
  else assert.equal(lexical(ctx,"calendar"),calendar,path);
  assert.deepEqual({...options},{overflow:"reject"},path);
  assert.equal(actualDurations.length,expected.length,path);
  assert.equal(actualDates.length,initial.length,path);
  assert.equal(dates.length,initial.length,path);
  assert.equal(durations.length,expected.length,path);
  durations.forEach((d,i)=>assert.equal(actualDurations[i],d,path));
  dates.forEach(({x,args},i)=>{
    assert.equal(actualDates[i],x,path);
    assert.ok(args.length===1 || args.length===2,path);
    if (args.length===2) assert.equal(args[1],options,path);
    if (iso) assert.equal("calendar" in args[0],false,path);
    else assert.equal(args[0].calendar,calendar,path);
    assert.equal(args[0].day,1,path);
    assert.deepEqual([x.year,x.monthCode,x.day],[args[0].year,args[0].monthCode,1],path);
    verifyDate(x,family,calendar,path);
  });

  let cursor=0;
  const take=tag=>{
    const e=events[cursor++];
    assert.equal(e?.tag,tag,path);
    return e;
  };
  const bags=new Set();
  let last;
  for (const d of durations) for (const {x} of dates) {
    const apply=(self,arg)=>{
      const e=take(method);
      assert.equal(e.self,self,path);
      assert.equal(e.start,x,path);
      assert.equal(e.duration,d,path);
      assert.equal(e.args.length,1,path);
      const out=save(e.out,family);
      verifyDate(out,family,calendar,path);
      if (typeof arg==="number") {
        const bag=e.args[0];
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.ok(!bags.has(bag),path);
        bags.add(bag);
        assert.deepEqual({...bag},{days:direction*arg},path);
        assert.equal(isoDay(calendar,out)-isoDay(calendar,self),arg,path);
      } else {
        assert.equal(e.args[0],arg,path);
        assert.deepEqual([out.year,out.month,out.day],shifted(calendar,self,direction*arg.months),path);
      }
      return out;
    };
    const leg=(self,target,reverse)=>{
      const prev=apply(self,-1);
      let amount=d;
      if (reverse) {
        const neg=take("negated");
        assert.equal(neg.self,d,path);
        assert.equal(neg.args.length,0,path);
        amount=save(neg.out,"Duration");
        assert.equal(amount.months,-d.months,path);
        assert.equal(amount.years,0,path);
        assert.equal(amount.days,0,path);
      }
      const middle=apply(prev,amount);
      const width=civilYear(calendar,middle.year).widths[middle.month-1];
      assert.equal(middle.daysInMonth,width,path);
      const {args}=take("same");
      assert.equal(args.length,reverse?2:3,path);
      assert.equal(args[0],middle.day,path);
      assert.equal(args[1],Math.min(prev.day,width),path);
      let final=middle;
      for (let day=middle.day;day<=width;day++) {
        assert.equal(final.day,day,path);
        final=apply(final,1);
      }
      assert.equal(final.day,1,path);
      assert.equal(String(final),String(target),path);
      let plain=final;
      if (zoned) {
        const projection=take("toPlainDateTime");
        assert.equal(projection.self,final,path);
        assert.equal(projection.args.length,0,path);
        plain=save(projection.out,resultKind);
        verifyDate(plain,resultKind,calendar,path);
      }
      const check=take("helper").args;
      assert.equal(check[0],plain,path);
      const name=reverse?"startReverseNextDay":"endYesterdayNextDay";
      assert.deepEqual(Array.from(check).slice(1),[
        target.year,target.month,target.monthCode,target.day,...(resultKind==="PlainDate"?[]:clock),
        name,target.era,target.eraYear,
      ],path);
      return final;
    };
    const expectedEnd=apply(x,d);
    const end=leg(x,expectedEnd,false);
    const start=leg(end,x,true);
    last={endYesterdayNextDay:end,startReverseNextDay:start,duration:d,start:x};
  }
  assert.equal(cursor,events.length,path);
  for (const [name,x] of Object.entries(last)) {
    assert.equal(ctx[name],x,path);
    assert.equal(String(original[name]),String(x),path);
  }
  for (const [x,text] of allocated) assert.equal(String(x),text,path);
  for (const realm of [ctx,original]) assert.equal(lexical(realm,"typeof endReverse"),"undefined",path);
}
