export function sampleHourOptions({Intl}) {
  const D = Intl.DateTimeFormat;
  const rows=[];
  const def=new D().resolvedOptions().locale;
  for (const base of new Set([def,"en","en-GB","de","ja","fr","zh","ar","hi"]))
    for(const hc of ["h11","h12","h23","h24"])
      for (const hasHour of [false,true])
        for (const [idx,options] of [
          {hour12:false,hourCycle:"h23"},{hour12:false},{hourCycle:"h23"},{},
          {hour12:true,hourCycle:"h23"},{hour12:true},{hourCycle:"h11"},
        ].entries()) {
          const o = new D(base+"-u-hc-"+hc,hasHour ? {...options,hour:"2-digit"} : options).resolvedOptions();
          rows.push([base,hc,hasHour,idx,o.locale,o.hourCycle,o.hour12,o.hour]);
        }
  return {def,rows};
}
