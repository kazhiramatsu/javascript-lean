import {execFileSync} from "node:child_process";
export function sampleOverlap() {
  function read() {
    const ms=Date.UTC(2024,8,19,19,23,37,847);
    const values=[new Date(ms),new Temporal.Instant(BigInt(ms)*1000000n),
      new Temporal.PlainDateTime(2024,9,19,12,23,37,847),new Temporal.PlainDate(2024,9,19),
      new Temporal.PlainYearMonth(2024,9),new Temporal.PlainMonthDay(9,19),
      new Temporal.PlainTime(12,23,37,847)];
    const opts=[{dateStyle:"short"},{year:"numeric"},{day:"2-digit"},{timeStyle:"long"},
      {hour:"2-digit"},{month:"2-digit"},{month:"2-digit",hour:"2-digit"}];
    const shot=opts.map(o=>{
      const f=new Intl.DateTimeFormat(undefined,{...o,calendar:"iso8601",timeZone:"America/Vancouver"});
      const r=f.resolvedOptions();
      const calls=Object.fromEntries(["format","formatRange","formatToParts","formatRangeToParts"].map(method=>{
        const strings=[],data=values.map(v=>{
          try {
            const result=method.startsWith("formatRange")?f[method](v,v):f[method](v);
            if(typeof result==="string")return result;
            const text=JSON.stringify(result);
            if(!strings.includes(text))strings.push(text);
            const shared=method==="formatRangeToParts"?result.every(p=>p.source==="shared"):true;
            return [strings.indexOf(text),text.length,shared];
          } catch(e) {return e.name;}
        });
        return [method,data];
      }));
      return [Object.keys(o).join("+"),r.locale,r.calendar,r.timeZone,calls];
    });
    console.log(JSON.stringify([process.version,ms,shot]));
  }
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],{encoding:"utf8"}));
}
