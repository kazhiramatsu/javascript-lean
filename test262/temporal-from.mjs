import assert from "node:assert/strict";
import { Script } from "node:vm";
import { verifyDate } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/from\/(?:era-boundary-(ethiopic|gregory|islamic-civil|islamic-tbla|islamic-umalqura|japanese|roc)|leap-months-(hebrew))\.js$/;
export const isFrom = path => pattern.test(path);

const lexical = (ctx,id) => new Script(id).runInContext(ctx,{timeout:1000});
const epoch = new Map([["reiwa",2018],["heisei",1988],["showa",1925],["taisho",1911],
  ["meiji",1867],["aa",-5500],["am",0],["ce",0],["roc",0],["ah",0]]);
function extendedYear(bag,path) {
  if (bag.calendar === "hebrew") return bag.year;
  const {era,eraYear} = bag;
  assert.ok(Number.isInteger(eraYear),path);
  if (["bce","broc","bh"].includes(era)) return 1-eraYear;
  assert.ok(epoch.has(era),path);
  return epoch.get(era)+eraYear;
}

// Recheck construction in a separate realm. The exact object (or its
// UTC projection) must reach the next helper once, before the next bag.
export function observeFrom(row,script,original,ctx) {
  const {path}=row;
  const [,family,era,lunar]=pattern.exec(path), calendar=era??lunar;
  assert.equal(lexical(original,"calendar"),calendar,path);
  const zoned=family==="ZonedDateTime", ym=family==="PlainYearMonth";
  const clock=zoned || family==="PlainDateTime";
  const projection=zoned?"PlainDateTime":family;
  const owner=ctx.Temporal[family], helpers=lexical(ctx,"TemporalHelpers");
  const allocated=new Set();
  let next, projected, options, count=0;
  const record=(v,type)=>{
    assert.equal(Object.getPrototypeOf(v),ctx.Temporal[type].prototype,path);
    assert.ok(!allocated.has(v),path);
    allocated.add(v);
    verifyDate(v,type,calendar,path);
    return v;
  };
  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      assert.equal(next,undefined,path);
      assert.equal(args.length,era?2:1,path);
      const [bag,opt]=args;
      assert.equal(bag.calendar,calendar,path);
      if (era) {
        assert.deepEqual(Reflect.ownKeys(opt),["overflow"],path);
        assert.equal(opt.overflow,"reject",path);
        if (options) assert.equal(opt,options,path);
        options=opt;
      }
      if (zoned) assert.equal(bag.timeZone,"UTC",path);
      if (clock) assert.deepEqual([bag.hour,bag.minute],[12,34],path);
      const v=record(Reflect.apply(fn,self,args),family);
      assert.equal(v.year,extendedYear(bag,path),path);
      if (!ym) assert.equal(v.day,bag.day,path);
      assert.ok("month" in bag || "monthCode" in bag,path);
      if ("month" in bag) assert.equal(v.month,bag.month,path);
      if ("monthCode" in bag) assert.equal(v.monthCode,bag.monthCode,path);
      next=v;
      return v;
    }
  });
  if (zoned) owner.prototype.toPlainDateTime=new Proxy(owner.prototype.toPlainDateTime,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(self,next,path);
      assert.equal(projected,undefined,path);
      projected=record(Reflect.apply(fn,self,args),projection);
      for (const k of ["year","month","day","monthCode","era","eraYear"])
        assert.equal(projected[k],self[k],path);
      return projected;
    }
  });
  const name="assert"+projection;
  helpers[name]=new Proxy(helpers[name],{
    apply(fn,self,args) {
      assert.equal(self,helpers,path);
      const [v,...expected]=args;
      assert.ok(v && v===(zoned?projected:next),path);
      const fields=[v.year,v.month,v.monthCode];
      if (!ym) fields.push(v.day);
      if (clock) fields.push(12,34,0,0,0,0);
      const label=expected[fields.length];
      assert.equal(typeof label,"string",path);
      fields.push(label,v.era,v.eraYear);
      if (ym && !["japanese","gregory","roc"].includes(calendar)) fields.push(null);
      assert.deepEqual(expected,fields,path);
      const result=Reflect.apply(fn,self,args);
      count++;
      next=projected=undefined;
      return result;
    }
  });
  script.runInContext(ctx,{timeout:3000});
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  if (era) assert.equal(lexical(ctx,"options"),options,path);
  assert.equal(next,undefined,path);
  assert.equal(count,calendar==="japanese"?31:4,path);
}
