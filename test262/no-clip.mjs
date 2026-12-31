import {execFileSync} from "node:child_process";
export function sampleNoClip() {
  function read() {
    const list=[];
    const low=[-271821,4,19],high=[275760,9,13];
    function show(label,fn) {
      try {return fn();}
      catch(e) {return [label,e.name,e.message];}
    }
    function parts(ps) {
      return ps.map(p=>[p.type,p.value,...(p.source===undefined?[]:[p.source[0]])]);
    }
    for(const [calendar,style] of [["iso8601","normal"],["gregory","normal"],["iso8601","long"],["iso8601","short"],["iso8601","ar"]]) {
      const options=style==="long"?{weekday:"long",year:"numeric",month:"long",day:"numeric"}:
        style==="short"?{weekday:"short",year:"numeric",month:"numeric",day:"numeric",hour:"numeric",minute:"numeric"}:
        style==="ar"?{year:"numeric",month:"numeric",day:"numeric"}:{};
      const df=new Intl.DateTimeFormat(style==="ar"?"ar-EG":"en",{...options,calendar});
      for(const shape of style==="normal"?["PlainDate","PlainDateTime","PlainYearMonth"]:style==="short"?["PlainDateTime"]:["PlainDate"]) {
        list.push(show(style+" "+shape,()=>{
          const args=shape==="PlainYearMonth"?[[-271821,4,calendar],[275760,9,calendar]]:
            shape==="PlainDate"?[[...low,calendar],[...high,calendar]]:
            [[...low,0,0,0,0,0,1,calendar],[...high,23,59,59,999,999,999,calendar]];
          const [first,last]=args.map(a=>new Temporal[shape](...a));
          return [calendar,style,shape,df.resolvedOptions().numberingSystem,
            ...[first,last].map(v=>show("single",()=>[df.format(v),parts(df.formatToParts(v))])),
            show("pair",()=>[df.formatRange(first,last),parts(df.formatRangeToParts(first,last))])];
        }));
      }
    }
    console.log(JSON.stringify([process.version,list]));
  }
  return JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,["-e","("+read.toString()+")()"],{encoding:"utf8"}));
}
