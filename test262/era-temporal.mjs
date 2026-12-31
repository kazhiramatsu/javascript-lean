import {execFileSync} from "node:child_process";
export function sampleEraFormats(){
  function read() {
    const F=new Intl.DateTimeFormat(['en'],{era:'narrow',timeZone:'UTC'});
    const groups=[[new Temporal.Instant(0n),new Temporal.Instant(1000000000n)],[new Date(0),new Date(1)]];
    const rows = groups.map(pair=>[F.formatRange(...pair), F.formatRangeToParts(...pair).map(({type,value,source})=>[type,value,source])]);
    console.log(JSON.stringify([process.version,rows]));
  }
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],{encoding:"utf8"}));
}
