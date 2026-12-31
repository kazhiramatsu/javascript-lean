import {execFileSync} from "node:child_process";

// Synthetic, no dependency on the test sources or the harness.
function query(){
  const safe=fn=>{try{return fn();}catch(e){return [e.name,e.message];}};
  const make=(loc,opt)=>new Intl.DateTimeFormat(loc,opt);
  const id=name=>safe(()=>make("en",{timeZone:name}).resolvedOptions().timeZone);
  const probes=["UTC","utc","Etc/GMT","Etc/UTC","GMT","Europe/Prague","Europe/Bratislava",
    "Australia/Canberra","Atlantic/Jan_Mayen","Pacific/Truk","Etc/UCT","Etc/GMT0",
    "Asia/Calcutta","Asia/Kolkata","US/Eastern","Zulu","Pacific/Apia","Europe/Kiev"];
  const zones=probes.map(s=>[s,id(s),id(s.toUpperCase()),id(s.toLowerCase())]);
  const wrong=["","MEZ","Pacific Time","cnsha","invalid","Europe/İstanbul","asıa/baku","europe/brußels"];
  const legacy="ACT AET AGT ART AST BET BST CAT CNT CST CTT EAT ECT IET IST JST MIT NET NST PLT PNT PRT PST SST VST".split(" ");
  const invalid=wrong.map(s=>[s,id(s)]);
  const old=legacy.map(s=>[s,id(s)]);
  const current=Intl.supportedValuesOf("timeZone");
  const exceptions=current.filter(s=>[s,s.toUpperCase(),s.toLowerCase()].some(t=>id(t)!==s));
  const epoch=["Asia/Calcutta","Asia/Kolkata"].map(timeZone=>safe(()=>{
    const d=make("en",{timeZone,timeZoneName:"long",year:"numeric",month:"long",day:"numeric",hour:"numeric",minute:"numeric"});
    return [d.resolvedOptions(),d.format(0),d.formatToParts(0)];
  }));
  const cal=(loc,calendar)=>safe(()=>{
    const r=make(loc,{calendar}).resolvedOptions();return [r.locale,r.calendar];
  });
  const calendars=["islamicc","islamic","islamic-rgsa","islamic-tbla","iso8601","buddhist","chinese",
    "coptic","dangi","ethioaa","ethiopic","gregory","hebrew","indian","islamic-civil",
    "islamic-umalqura","japanese","persian","roc","bangla","gujarati","kannada","marathi",
    "odia","tamil","telugu","vikram"].map(s=>[s,cal("en",s),cal("en-u-ca-"+s)]);
  const options=[["iso8601","invalid"],["invalid","invalid2"],["gregory","iso8601"],["iso8601","iso8601"]]
    .map(([x,y])=>[x,y,cal("en-u-ca-"+x,y)]);
  const cycle=(loc,o)=>safe(()=>{
    const r=make(loc,o).resolvedOptions(); return [r.locale,r.hourCycle,r.hour12,r.hour];
  });
  const defaults=["en","fr","it","ja","zh","ko","ar","hi"].map(l=>[l,...[undefined,false,true]
    .map(hour12=>cycle(l,{hour12,hour:"numeric"}))]);
  const styles=["h11","h12","h23","h24"].map(hourCycle=>[hourCycle,...[
    {hour:"numeric"},{dateStyle:"short"},{timeStyle:"short"},{timeStyle:"short",hour12:false},{timeStyle:"short",hour12:true}]
    .map(o=>cycle("en-u-hc-h23",{...o,hourCycle}))]);
  return {version:process.version,icu:process.versions.icu,tz:process.versions.tz,
    base:make().resolvedOptions(),zones,invalid,old,total:current.length,exceptions,epoch,
    calendars,options,defaults,styles};
}

export function sampleIntlZoneIds() {
  return [query(),JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,
    ["-e","console.log(JSON.stringify(("+query.toString()+")()))"],{encoding:"utf8"}))];
}
