import {execFileSync} from "node:child_process";
export function sampleIgnoreZone() {
  function read() {
    const values=["2011-12-30T12:00:00","2026-03-08T02:00:00"];
    const zones=["Pacific/Apia","America/Los_Angeles"];
    const data=[];
    for(const [family,endpoint] of [["PlainDateTime",0],["PlainDateTime",1],["PlainDate",0],["PlainTime",1]]) {
      const [a,b]=values.map(s=>Temporal[family].from(s)),x=endpoint?b:a;
      const dtf=new Intl.DateTimeFormat("en-US",{dateStyle:"short",timeStyle:"short",timeZone:zones[endpoint]});
      try {
        data.push([family,zones[endpoint],dtf.format(x),dtf.formatRange(a,b),
          dtf.formatToParts(x).map(p=>[p.type,p.value]),
          dtf.formatRangeToParts(a,b).map(p=>[p.type,p.value,p.source])]);
      } catch(e){ data.push([family,zones[endpoint],e.name,e.message]); }
    }
    console.log(JSON.stringify([process.version,data]));
  }
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],{encoding:"utf8"}));
}
