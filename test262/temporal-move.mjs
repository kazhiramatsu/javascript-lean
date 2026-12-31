import assert from "node:assert/strict";
import { isFrom, observeFrom } from "./temporal-from.mjs";
import { Script } from "node:vm";
import { monthCode, verifyDate, validateYear } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(add|subtract)\/(basic|era-boundary|proleptic|constrain-day|leap-year|leap-months)-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
const bareISO = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(add|subtract)\/basic-arithmetic\.js$/;
const kinds = new Map([
  ["PlainDate","temporalMoveDate"],["PlainDateTime","temporalMoveTime"],
  ["PlainYearMonth","temporalMoveMonth"],["ZonedDateTime","temporalMoveZoned"],
]);
export const moveProfiles = new Set([...kinds.values(),"temporalMoveISO","temporalRows","temporalFrom"]);
export function moveProfile(path) {
  if (bareISO.test(path)) return "temporalMoveISO";
  if (isFrom(path)) return "temporalFrom";
  const p = pattern.exec(path);
  if (!p) return;
  if (p[3] === "constrain-day" && ["indian","islamic-umalqura"].includes(p[4])) {
    if (p[1] !== "PlainYearMonth") return "temporalRows";
    return;
  }
  return kinds.get(p[1]);
}

const lexical = (ctx,key) => new Script(key).runInContext(ctx,{timeout:1000});
const fields = ["years","months","weeks","days"];
const clock = ["hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const stamps = d => fields.map(k=>d[k]);

// Project the source month code into the requested year before moving
// the ordinal month. Non-leap years map Adar I to Adar, but repeat a
// Chinese or Dangi leap month under its ordinary month number.
export function destination(calendar,start,amount,reject,provider=validateYear) {
  const [years,months,weeks,days] = amount;
  let year=start.year+years;
  let plan=provider(calendar,year);
  const ordinal = code => plan.widths.findIndex((_,i)=>monthCode(plan,i+1)===code);
  let slot=ordinal(start.monthCode);
  if (slot<0) {
    assert.ok(start.monthCode.endsWith("L"),calendar);
    assert.ok(["hebrew","chinese","dangi"].includes(calendar),calendar);
    if (reject) return;
    slot=ordinal(calendar==="hebrew"?"M06":start.monthCode.slice(0,-1));
    assert.ok(slot>=0,calendar);
  }
  slot+=months;
  while (slot<0) {
    plan=provider(calendar,--year);
    slot+=plan.widths.length;
  }
  while (slot>=plan.widths.length) {
    slot-=plan.widths.length;
    plan=provider(calendar,++year);
  }
  const max=plan.widths[slot], anchor=start.day??1;
  if (reject && anchor>max) return;
  const ordinalDay=plan.widths.slice(0,slot).reduce((sum,n)=>sum+n,0)+Math.min(anchor,max)-1;
  return plan.start+ordinalDay+weeks*7+days;
}

// First run the unmodified Script in the original realm. This second
// pass traces allocations, argument identity, abrupt completions and
// the final object consumed by each TemporalHelpers assertion.
export function observeMove(row,script,original,ctx) {
  if (isFrom(row.path)) return observeFrom(row,script,original,ctx);
  const {path}=row;
  const iso = bareISO.test(path);
  const [,family,method,,calendar="iso8601"] = (iso ? bareISO : pattern).exec(path);
  const checkCalendar = realm => {
    if (iso) assert.equal(lexical(realm,"typeof calendar"),"undefined",path);
    else assert.equal(lexical(realm,"calendar"),calendar,path);
  };
  checkCalendar(original);
  const zoned=family==="ZonedDateTime", ym=family==="PlainYearMonth";
  const helperFamily=zoned?"PlainDateTime":family;
  const direction=method==="subtract"?-1:1;
  const owner=ctx.Temporal[family], duration=ctx.Temporal.Duration;
  const C=owner.prototype;
  const values=new Map(), amounts=new Map(), pending=new Set(), projected=new Set();
  const errors=[], checked=[];
  let uses=0, caught=0, constructed=0, option;
  const remember=(x,kind=family)=>{
    assert.equal(Object.getPrototypeOf(x),ctx.Temporal[kind].prototype,path);
    assert.ok(!values.has(x),path);
    values.set(x,String(x));
    verifyDate(x,kind,calendar,path);
    return x;
  };
  const reject=args=>{
    assert.ok(args.length===1 || args.length===2,path);
    if (args.length===1) return false;
    const a=args[1];
    assert.deepEqual(Reflect.ownKeys(a),["overflow"],path);
    assert.equal(a.overflow,"reject",path);
    if (option) assert.equal(a,option,path);
    option=a;
    return true;
  };
  ctx.Temporal.Duration=new Proxy(duration,{
    construct(fn,args,target) {
      assert.equal(target,ctx.Temporal.Duration,path);
      assert.ok(args.length>=1 && args.length<=4 && args.every(Number.isSafeInteger),path);
      const d=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(d),duration.prototype,path);
      assert.ok(!amounts.has(d),path);
      const input=fields.map((_,i)=>args[i]||0);
      assert.deepEqual(stamps(d),input,path);
      assert.ok(clock.every(k=>d[k]===0),path);
      amounts.set(d,input);
      return d;
    }
  });
  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      const strict=reject(args);
      const bag=args[0];
      if (iso) assert.equal("calendar" in bag,false,path);
      else assert.equal(bag.calendar,calendar,path);
      constructed++;
      const v=remember(Reflect.apply(fn,self,args));
      for (const k of ["year","monthCode","month"]) {
        if (Object.hasOwn(bag,k)) assert.equal(v[k],bag[k],path);
      }
      if (!ym) {
        const width=validateYear(calendar,v.year).widths[v.month-1];
        assert.ok(Number.isSafeInteger(bag.day) && bag.day>0 && width>0,path);
        assert.equal(v.day,strict?bag.day:Math.min(bag.day,width),path);
      }
      return v;
    }
  });
  C[method]=new Proxy(C[method],{
    apply(fn,self,args) {
      assert.ok(values.has(self),path);
      const parts=amounts.get(args[0]);
      assert.ok(parts,path);
      if (ym) assert.ok(parts[2]===0 && parts[3]===0,path);
      const expected=destination(calendar,self,parts.map(n=>n*direction),reject(args));
      pending.delete(self);
      uses++;
      let result;
      try {
        result=Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(expected,undefined,path);
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        assert.equal(error.constructor,ctx.RangeError,path);
        errors.push(error);
        throw error;
      }
      assert.notEqual(expected,undefined,path);
      remember(result);
      const plan=validateYear(calendar,result.year);
      const actual=plan.start+plan.widths.slice(0,result.month-1).reduce((a,b)=>a+b,0)
        +(result.day??1)-1;
      assert.equal(actual,expected,path);
      pending.add(result);
      return result;
    }
  });
  if (zoned) C.toPlainDateTime=new Proxy(C.toPlainDateTime,{
    apply(fn,self,args) {
      assert.ok(pending.delete(self),path);
      assert.equal(args.length,0,path);
      const result=remember(Reflect.apply(fn,self,args),helperFamily);
      assert.deepEqual([result.year,result.month,result.day],[self.year,self.month,self.day],path);
      projected.add(result);
      return result;
    }
  });
  const helpers=lexical(ctx,"TemporalHelpers"), name="assert"+helperFamily;
  helpers[name]=new Proxy(helpers[name],{
    apply(fn,self,args) {
      assert.equal(self,helpers,path);
      const result=args[0];
      assert.ok((zoned?projected:pending).delete(result),path);
      checked.push(result);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],ctx.RangeError,path);
      const before=errors.length;
      const v=Reflect.apply(fn,self,args);
      assert.equal(errors.length,before+1,path);
      caught++;
      return v;
    }
  });
  script.runInContext(ctx,{timeout:3000});
  checkCalendar(ctx);
  if (iso) assert.deepEqual([constructed,amounts.size,uses,checked.length,caught],[39,30,68,64,0],path);
  if (option) assert.equal(lexical(ctx,"options"),option,path);
  assert.ok(checked.length+caught>0 && uses>=checked.length+caught,path);
  assert.deepEqual([pending.size,projected.size,caught],[0,0,errors.length],path);
  for (const [x,text] of values) assert.equal(String(x),text,path);
  for (const [d,input] of amounts) assert.deepEqual(stamps(d),input,path);
}
