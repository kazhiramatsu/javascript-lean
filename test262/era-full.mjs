import {execFileSync} from "node:child_process";
export function sampleEraFormats() {
  function read() {
    function inputs(index,right,pair,parts) {
  switch(index) {
    case 0: return [2025,11,right?5:4,...(parts&&pair?["gregory"]:[])];
    case 1: return [2025,right?12:11,"gregory"];
    case 2: return [11,right?14:4,"gregory"];
    case 3: return [right?17:14,46];
    case 4: return pair?[2025,11,right?15:4,14,right?47:16,0,0,0,0,"gregory"]:[2025,11,4,14,46];
    case 5: return [right?1000000000n:0n];
    default: throw new Error("unexpected Temporal constructor");
  }
}

    function call(f) {
      try { return f(); }
      catch(e) { return [e.name,e.message]; }
    }
    function run(method) {
      const pair=method.startsWith("formatRange"),parts=method.endsWith("ToParts");
      const F=new Intl.DateTimeFormat(["en"],{era:"narrow",...(pair&&!parts?{timeZone:"UTC"}:{})});
      const family=["PlainDate","PlainYearMonth","PlainMonthDay","PlainTime","PlainDateTime","Instant"];
      const output=family.map((key,i)=>{
        const make=b=>new Temporal[key](...inputs(i,b,pair,parts));
        const args=pair?[make(false),make(true)]:[make(false)];
        return [key,call(()=>F[method](...args))];
      });
      const date=call(()=>pair?F[method](new Date(0),new Date(1)):F[method](new Date(0)));
      const full=call(()=>new Date(0).toLocaleString(["en"],{era:"narrow"}));
      return [method,F.resolvedOptions(),output,date,full];
    }
    console.log(JSON.stringify([process.version,...["format","formatRange","formatToParts","formatRangeToParts"].map(run)]));
  }
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],{encoding:"utf8"}));
}
