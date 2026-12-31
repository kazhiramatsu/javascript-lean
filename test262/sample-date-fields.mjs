export function sampleDateFields({Intl,Date,Temporal}) {
  const D=Intl.DateTimeFormat;
  const parts=xs=>xs.map(p=>[p.type,p.value,...(p.source?[p.source]:[])]);
  const digits=["latn","arab","deva","hanidec"].map(numbering=>{
    const locale=numbering==="latn"?"en-US":"en-US-u-nu-"+numbering;
    return [locale,...[
      {hour:"numeric",minute:"numeric",second:"numeric"},
      {hour:"numeric",minute:"numeric",second:"numeric",fractionalSecondDigits:3},
      {hour:"2-digit",minute:"2-digit",second:"2-digit"},
      {second:"numeric"}
    ].map(o=>new D(locale,o).format(new Date(2024,0,1,2,35,6,789)))];
  });
  const month=new D("en",{month:"long",day:"numeric"});
  const short=new D("en-US",{timeStyle:"short"});
  const styles=["full","long","medium","short"].map(s=>[
    s,new D("en-US",{timeZone:"UTC",dateStyle:s}).format(new Date("1886-05-01T14:12:47Z")),
    ...[true,false].map(hour12=>new D("en-US",{timeZone:"UTC",timeStyle:s,hour12})
      .format(new Date("1886-05-01T14:12:47Z")))
  ]);
  const range=[{dateStyle:"short"},{},{year:"numeric",month:"short",day:"numeric"}].map(o=>{
    const d=new D("en-US",o);
    return [86400000,Date.UTC(2019,0,3)].map((a,i)=>{
      const b=i===0?366*86400000:Date.UTC(2019,0,5);
      return [d.formatRange(a,b),parts(d.formatRangeToParts(a,b))];
    });
  });
  const lunar=["chinese","dangi"].map(c=>{
    const d=new D("en-US-u-ca-"+c,{timeZone:"UTC"});
    const epochs=[1900,2000,2100].map(y=>Date.UTC(y,0,1));
    return [c,epochs.map(t=>parts(d.formatToParts(t))),
      parts(d.formatRangeToParts(epochs[0],epochs[1])),
      parts(d.formatRangeToParts(epochs[1],epochs[2]))];
  });
  const lunarYear=["en","zh"].map(l=>{
    const d=new D(l+"-u-ca-chinese",{year:"numeric"});
    const t=new Date(2019,5,1);
    return [l,d.format(t),parts(d.formatToParts(t))];
  });
  const era=new D("en-US",{year:"numeric",era:"short",timeZone:"UTC"});
  return {zone:new D().resolvedOptions().timeZone,digits,styles,
    weekday:new D("de",{weekday:"short",day:"numeric",month:"long"}).format(new Date(2022,11,24)),
    era:[0,-62151602400000,-8640000000000000].map(t=>[new Date(t).getUTCFullYear(),era.format(t)]),
    month:[month.resolvedOptions(),month.format(Date.UTC(2020,4,15))],
    short:[short.format(0),parts(short.formatToParts(0))],range,lunar,lunarYear,
    dangiYear:Temporal?new Temporal.PlainDate(1,1,1,"dangi").year:null};
}
