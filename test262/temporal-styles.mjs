import {execFileSync} from "node:child_process";
function read() {
  function probe(fn) {
    try{return fn();}
    catch(e){return [e.name,e.message];}
  }
  const zone="Pacific/Apia",styles=["full","long","medium","short"];
  const contexts=[...styles.map(dateStyle=>({dateStyle})),...styles.map(timeStyle=>({timeStyle})),
    ...styles.flatMap(dateStyle=>styles.map(timeStyle=>({dateStyle,timeStyle})))];
  const en=o=>new Intl.DateTimeFormat("en-US",o);
  const values=[
    new Temporal.PlainDate(2021,8,4),new Temporal.PlainDateTime(2222,3,4,5,6,7,888,999,111),
    new Temporal.PlainMonthDay(3,4,"gregory",5678),new Temporal.PlainTime(0,34,56,777,888,999),
    new Temporal.PlainYearMonth(2222,1,"gregory",30)
  ];
  const table=values.map(v=>contexts.map(o=>probe(()=>en({...o,timeZone:zone}).format(v))));
  const dtf=en({timeZone:zone});
  const pairs=[
    [values[0],new Temporal.PlainDate(2021,8,5)],
    [0,23].map(h=>new Temporal.PlainDateTime(2021,8,4,h,30,45,123,456,789)),
    [4,5].map(d=>new Temporal.PlainMonthDay(8,d,"gregory")),
    [0,23].map(h=>new Temporal.PlainTime(h,30,45,123,456,789)),
    [8,9].map(m=>new Temporal.PlainYearMonth(2021,m,"gregory"))
  ];
  function parts(ps) {return ps.map(p=>[p.type,p.value,p.source]);}
  const date=en({dateStyle:"short"}),time=en({timeStyle:"short"}),weekday=en({weekday:"long",timeZone:"+00:00"});
  const zoneParts=[parts(time.formatToParts(0)),parts(time.formatRangeToParts(0,86400)),
    parts(date.formatRangeToParts(86400000,366*86400000))];
  const results=pairs.map(([a,b])=>probe(()=>[dtf.format(a),dtf.format(b),parts(dtf.formatToParts(a)),
    dtf.formatRange(a,b),parts(dtf.formatRangeToParts(a,b))]));
  const day=[weekday.resolvedOptions(),weekday.format(new Date("1976-11-18T15:23:30")),
    weekday.format(Temporal.PlainDateTime.from("1976-11-18T15:23:30"))];
  console.log(JSON.stringify([process.version,table,time.resolvedOptions(),zoneParts,results,day]));
}

export function sampleTemporalStyles() {
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],
    {encoding:"utf8"}));
}
