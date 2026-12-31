// Separate, synthetic capability probe. No original Test262 source.
export function sampleSubsecondRange() {
  const t=Date.UTC(2020,0,4,12,8,7,0);
  const rows=[];
  for(const digits of [1,2,3]) {
    const f=new Intl.DateTimeFormat("en",{minute:"numeric",second:"numeric",fractionalSecondDigits:digits});
    for(const diff of [1,30,250]) {
      const end=t+diff;
      rows.push({digits,diff,zone:f.resolvedOptions().timeZone,
        left:f.format(t),right:f.format(end),range:f.formatRange(t,end),
        interval:f.formatRangeToParts(t,end).map(({type,value,source})=>[type,value,source])});
    }
  }
  return {node:process.version,icu:process.versions.icu,rows};
}
