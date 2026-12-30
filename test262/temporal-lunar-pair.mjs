import assert from "node:assert/strict";
import { Script } from "node:vm";
import { verifyDate } from "./temporal-merge.mjs";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/monthCode\/(chinese|dangi)-calendar-dates\.js$/;

export function lunarPairSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,family,calendar] = hit;
  return {family,calendar,features:["Temporal"],profile:"temporalLunarPair"};
}

const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});

// This is a second execution in a fresh realm. Observe the actual receiver,
// argument and helper identities before checking the table after the loop.
export function observeLunarPair(row,script,ctx) {
  const {path} = row, {family,calendar} = lunarPairSite(path);
  const ym = family === "PlainYearMonth", zoned = family === "ZonedDateTime";
  const familyOut = zoned ? "PlainDateTime" : family;
  const C = ctx.Temporal[family], helper = lexical(ctx,"TemporalHelpers");
  const seen = new Set(), visits = [], undo = [];
  const expected = ["number","code","reject","constrain"];
  let step = 0, x;
  function wrap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
    undo.push(()=>Object.defineProperty(o,k,d));
  }
  function fresh(o,proto) {
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
    return o;
  }
  function stamp(v) {
    return [v.year,v.month,v.monthCode,...(ym?[]:[v.day])];
  }
  function instance(fn,self,args) {
    const result = fresh(Reflect.apply(fn,self,args),C.prototype);
    verifyDate(result,family,calendar,path,true);
    return result;
  }
  try {
    wrap(C,"from",(fn,self,args)=>{
      const action = expected[step];
      assert.equal(self,C,path);
      assert.equal(args.length,action==="reject"?2:1,path);
      const bag = fresh(args[0],ctx.Object.prototype);
      const field = action==="code"?"monthCode":"month";
      assert.deepEqual(Reflect.ownKeys(bag),["year",field,...(ym?[]:["day"]),
        ...(zoned?["timeZone"]:[]),"calendar"],path);
      assert.equal(bag.calendar,calendar,path);
      assert.equal(bag.timeZone,zoned?"UTC":undefined,path);
      if (step===0) x = {inputs:[],dates:[],checked:0};
      assert.equal(x.checked,Math.min(step,2),path);
      x.inputs.push(bag);
      if (step>=2) {
        assert.ok(x.equal,path);
        assert.equal(bag.month,15,path);
        if (!ym) assert.equal(bag.day,1,path);
      }
      if (action==="reject") {
        const opts = fresh(args[1],ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(opts),["overflow"],path);
        assert.equal(opts.overflow,"reject",path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          fresh(error,ctx.RangeError.prototype);
          step++;
          throw error;
        }
        assert.fail(path);
      }
      const result = instance(fn,self,args);
      if (action==="constrain") {
        assert.equal(result.year,bag.year,path);
        assert.equal(result.monthCode,"M12",path);
        if (!ym) assert.equal(result.day,1,path);
        visits.push(x);
        x = undefined;
        step = 0;
      } else {
        x.dates.push(result);
        step++;
      }
      return result;
    });
    if (zoned) wrap(C.prototype,"toPlainDateTime",(fn,self,args)=>{
      assert.equal(self,x.dates[x.checked],path);
      assert.equal(args.length,0,path);
      assert.equal(x.plain,undefined,path);
      x.plain = fresh(Reflect.apply(fn,self,args),ctx.Temporal.PlainDateTime.prototype);
      verifyDate(x.plain,familyOut,calendar,path,true);
      return x.plain;
    });
    wrap(helper,"assert"+familyOut,(fn,self,args)=>{
      const n = x.checked;
      assert.equal(step,n+1,path);
      assert.equal(self,helper,path);
      assert.equal(args[0],zoned?x.plain:x.dates[n],path);
      const clock = familyOut==="PlainDateTime"?[0,0,0,0,0,0]:[];
      const values = stamp(x.dates[n]);
      assert.deepEqual(stamp(args[0]),values,path);
      const ref = ym ? Number(args[0].toString({calendarName:"always"}).slice(8,10)) : null;
      assert.deepEqual(Array.from(args).slice(1),[...values,...clock,
        "constructing "+family+" from month "+expected[n],...(ym?[undefined,undefined,ref]:[])],path);
      const result = Reflect.apply(fn,self,args);
      x.plain = undefined;
      x.referenceDay = ref;
      x.checked++;
      return result;
    });
    wrap(C.prototype,"equals",(fn,self,args)=>{
      assert.equal(x.checked,2,path);
      assert.equal(x.equal,undefined,path);
      assert.equal(self,x.dates[0],path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],x.dates[1],path);
      x.equal = Reflect.apply(fn,self,args);
      assert.equal(x.equal,true,path);
      return x.equal;
    });
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(x,undefined,path);
    assert.equal(lexical(ctx,"calendar"),calendar,path);
    const cases = lexical(ctx,"leapMonthCases");
    assert.equal(cases.length,26,path);
    assert.equal(visits.length,cases.length,path);
    for (const [i,v] of visits.entries()) {
      const row = fresh(cases[i],ctx.Object.prototype);
      const {year,month,monthCode,day} = row;
      assert.equal(v.inputs[0].month,month,path);
      assert.equal(v.inputs[1].monthCode,monthCode,path);
      for (const bag of v.inputs) assert.equal(bag.year,year,path);
      for (const date of v.dates) assert.deepEqual(stamp(date),[year,month,monthCode,...(ym?[]:[day])],path);
      if (ym) assert.equal(v.referenceDay,row.referenceDay,path);
    }
    for (const key of ["year","month","monthCode",ym?"referenceDay":"day"])
      assert.equal(lexical(ctx,key),cases.at(-1)[key],path);
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
