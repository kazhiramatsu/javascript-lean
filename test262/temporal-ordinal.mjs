import assert from "node:assert/strict";
import { Script } from "node:vm";
import { monthCode, validateYear } from "./temporal-merge.mjs";

const pathPattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(add|subtract)\/leap-month-(chinese|dangi|hebrew)-numerical-months\.js$/;
export const isOrdinal = path => pathPattern.test(path);

const read=(ctx,name)=>new Script(name).runInContext(ctx,{timeout:1000});
const noTime=["hour","minute","second","millisecond","microsecond","nanosecond"];
function receiver(value,family,calendar,label) {
  assert.equal(value.calendarId,calendar,label);
  const {year,month,monthCode:code}=value;
  const plan=validateYear(calendar,year);
  assert.equal(monthCode(plan,month),code,label);
  assert.ok(code.endsWith("L"),label);
  const hour=value.hour??0;
  assert.ok(Number.isInteger(hour) && hour>=0 && hour<24,label);
  const midnight=plan.start+plan.widths.slice(0,month-1).reduce((a,b)=>a+b,0);
  if (family==="PlainYearMonth") {
    assert.equal(value.toPlainDate({day:1}).monthCode,code,label);
  } else {
    assert.equal(value.day,1,label);
    if (family!=="PlainDate") assert.ok(noTime.slice(1).every(k=>value[k]===0),label);
  }
  if (family==="ZonedDateTime") {
    assert.equal(value.timeZoneId,"UTC",label);
    assert.equal(value.epochNanoseconds,BigInt(midnight*24+hour)*3600000000000n,label);
  }
  const iso=new Date(midnight*86400000).toISOString().split("T")[0];
  assert.equal(value.toString({calendarName:"always"}).slice(0,iso.length),iso,label);
  return [year,month,code,hour];
}

// The original realm has finished. The second records the identity of
// the thrown exception and the receiver at both method calls.
export function observeOrdinal({path},script,original,ctx) {
  const [,family,method,calendar]=pathPattern.exec(path);
  const pristine=receiver(read(original,"instance"),family,calendar,path);
  const expectedYears=read(original,"oneYear").years;
  const C=ctx.Temporal[family], D=ctx.Temporal.Duration;
  let value,duration,calls=0,caught=0,raised;
  const seen=new Set(), errors=new Set();
  C.from=new Proxy(C.from,{
    apply(fn,self,args) {
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      assert.equal(value,undefined,path);
      const bag=args[0];
      value=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(value),C.prototype,path);
      assert.deepEqual(receiver(value,family,calendar,path),pristine,path);
      assert.deepEqual([bag.calendar,bag.year,bag.month],[calendar,value.year,value.month],path);
      const keys=["calendar","year","month"];
      if (family!=="PlainYearMonth") { keys.push("day"); assert.equal(bag.day,1,path); }
      if (family==="ZonedDateTime") { keys.push("timeZone"); assert.equal(bag.timeZone,"UTC",path); }
      if (Object.hasOwn(bag,"hour")) keys.push("hour");
      assert.equal(value.hour??0,bag.hour??0,path);
      assert.deepEqual(Reflect.ownKeys(bag).sort(),keys.sort(),path);
      return value;
    }
  });
  ctx.Temporal.Duration=new Proxy(D,{
    construct(fn,args,target) {
      assert.ok(caught===1 && calls===1 && duration===undefined,path);
      assert.equal(target,ctx.Temporal.Duration,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],expectedYears,path);
      duration=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(duration),D.prototype,path);
      assert.equal(duration.years,expectedYears,path);
      assert.ok(["months","weeks","days",...noTime.map(k=>k+"s")].every(k=>duration[k]===0),path);
      return duration;
    }
  });
  C.prototype[method]=new Proxy(C.prototype[method],{
    apply(fn,self,args) {
      assert.ok(calls<2 && calls===caught && value!==undefined,path);
      assert.equal(self,value,path);
      assert.equal(args.length,2,path);
      const [arg,options]=args;
      if (!calls) assert.match(arg,/^P[0-9]{1,9}Y[0-9]{1,9}M$/,path);
      else assert.ok(arg===duration && duration!==undefined,path);
      assert.deepEqual(Reflect.ownKeys(options),["overflow"],path);
      assert.equal(options.overflow,"reject",path);
      assert.ok(!seen.has(options),path);
      seen.add(options);
      const n=calls?duration.years:Number(arg.slice(1,arg.indexOf("Y")));
      const dest=validateYear(calendar,value.year+(method==="add"?n:-n));
      assert.ok(!dest.widths.some((_,i)=>monthCode(dest,i+1)===value.monthCode),path);
      calls++;
      try { Reflect.apply(fn,self,args); }
      catch (err) {
        assert.equal(Object.getPrototypeOf(err),ctx.RangeError.prototype,path);
        assert.ok(!errors.has(err),path);
        errors.add(err);
        raised=err;
        throw err;
      }
      assert.fail(path);
    }
  });
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(calls,caught,path);
      raised=undefined;
      const invoke=args[1];
      args[1]=new Proxy(invoke,{
        apply(cb,receiver,params) {
          try { Reflect.apply(cb,receiver,params); }
          catch (e) {
            assert.ok(raised!==undefined && e===raised,path);
            throw e;
          }
          assert.fail(path);
        }
      });
      const result=Reflect.apply(fn,self,args);
      assert.equal(calls,++caught,path);
      return result;
    }
  });
  script.runInContext(ctx,{timeout:1500});
  assert.deepEqual([calls,caught,seen.size,errors.size],[2,2,2,2],path);
  assert.equal(read(ctx,"instance"),value,path);
  assert.equal(read(ctx,"oneYear"),duration,path);
  assert.deepEqual(receiver(value,family,calendar,path),pristine,path);
}
