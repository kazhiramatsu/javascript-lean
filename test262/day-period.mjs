import {execFileSync} from "node:child_process";
export function sampleDayPeriods() {
  function read() {
    const out = [];
    for (const dayPeriod of ["long","short","narrow"]) for (const hour of [undefined,"numeric"]) {
      const fmt = new Intl.DateTimeFormat("en",{dayPeriod,hour,timeZone:"UTC"});
      const result = Array.from({length:24},(_,i)=>fmt.formatToParts(Date.UTC(2020,0,1,i)).map(x=>x.type==="dayPeriod"?x.value:x.type==="hour"?"h":x.value).join(""));
      out.push([dayPeriod,hour,result.flatMap((r,i)=>i===0||result[i-1]!==r?[[i,r]]:[])]);
    }
    console.log(JSON.stringify([process.version, out]));
  }
  return [process.execPath,process.env.TEST262_TEMPORAL_NODE].map(exe=>JSON.parse(execFileSync(exe,["-e","("+read.toString()+")()"],{encoding:"utf8"})));
}
