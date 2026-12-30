import assert from "node:assert/strict";
import { runCalendarPlan } from "./temporal-calendar-input.mjs";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/withCalendar\/calendar-time-string\.js$/;

export function calendarClockSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  return {family:hit[1],method:true,kind:"time",features:["Temporal"],profile:"temporalCalendarClock"};
}

function clocks() {
  const date = "1976-11-18T", full = date+"15:23:30";
  const samples = ["15:23","15:23:30","15:23:30.123","15:23:30.123456","15:23:30.123456789"];
  for (let n=1;n<=9;n++) samples.push(full+"."+"123456789".slice(0,n));
  samples.push(full+",12",full+".12-02:00","152330","152330.1","152330-08",
    "152330.1-08","152330-0800","152330.1-0800");
  for (const year of ["1976","+001976"]) {
    const a = year+"-11-18T", b = year+"1118T";
    samples.push(a+"152330.1+00:00",b+"15:23:30.1+00:00",a+"15:23:30.1+0000",
      a+"152330.1+0000",b+"15:23:30.1+0000",b+"152330.1+00:00",b+"152330.1+0000");
  }
  return samples.concat(["15","T15:23:30","t152330"]);
}

export function observeCalendarClock({path},script,ctx) {
  const site = calendarClockSite(path), ctor = ctx.Temporal[site.family];
  const expected = {year:1976,month:11,day:18};
  if (site.family !== "PlainDate") Object.assign(expected,{hour:12,minute:34});
  if (site.family === "ZonedDateTime") expected.timeZone = "UTC";
  let peer;
  wrap(ctor,"from",(fn,self,args)=>{
    assert.equal(peer,undefined,path);
    assert.equal(self,ctor,path);
    assert.equal(args.length,1,path);
    assert.deepEqual(Reflect.ownKeys(args[0]),Object.keys(expected),path);
    assert.deepEqual({...args[0]},expected,path);
    peer = Reflect.apply(fn,self,args);
    for (const [key,value] of Object.entries(expected))
      assert.equal(peer[key === "timeZone" ? "timeZoneId" : key],value,path);
    return peer;
  });
  const rows = clocks().map(s=>[s]);
  assert.equal(rows.length,39,path);
  runCalendarPlan(path,script,ctx,site,rows,()=>peer);
  assert.ok(peer,path);
}
