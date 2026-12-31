import {execFileSync} from "node:child_process";
export function sampleLunarFields({Intl,Date,Temporal}) {
 const D=Intl.DateTimeFormat;
 const parts=xs=>xs.map(p=>[p.type,p.value,...(p.source?[p.source]:[])]);
 function calendar(c){
   const f=new D('en-US-u-ca-'+c,{timeZone:'UTC'});
   const date=(y,m=1,d=1)=>new Date(Date.UTC(y,m-1,d));
   const isChi=c==='chinese';
   const rows=[[1900,1,1],[1999,12,8],isChi?[2099,12,12]:[2049,12,25]];
   const single=rows.map(([y,m,d],i)=>[date(y,m,d).toISOString(),parts(f.formatToParts(date(y,m,d))),parts(f.formatToParts(date([1900,2000,isChi?2100:2050][i])))]);
   const range=[[2000,1900],[1900,isChi?2100:2050]].map(([a,b])=>parts(f.formatRangeToParts(date(a),date(b))));
   return [c,single,range]
 }
 const offset=typeof Temporal==='object'?new Temporal.PlainDate(1,1,1,'dangi').year:null;
 const eras=Object.entries({gregory:[-100,2025],"islamic-civil":[600,2025],"islamic-tbla":[600,2025],"islamic-umalqura":[600,2025],japanese:[-100,1850,1880,1920,1930,1990,2025],roc:[1900,2025],buddhist:[-600,2025],coptic:[250,2025],ethioaa:[-5550,2025],hebrew:[-3800,2025],indian:[70,2025],persian:[600,2025],chinese:[2025],dangi:[2025]}).map(([calendar,ys])=>{
   const f=new D('en',{calendar,era:'long',year:'numeric'});
   return [calendar,ys.map(y=>{const d=new Date(0);d.setFullYear(y,5,15);d.setHours(0,0,0,0);return parts(f.formatToParts(d))})]
 });
 const leap=["chinese","dangi","hebrew"].map(c=>{
   const f=new D('en-u-ca-'+c,{year:'numeric',month:'long',day:'numeric'});
   return [c,(c==='hebrew'?[[2024,2,15],[2023,2,15]]:[[2020,4,23],[2019,4,15]]).map(d=>{const v=new Date(...d);return [f.format(v),parts(f.formatToParts(v))]})]
 });
 function compare(c){
   const f=new D('en',{calendar:c,timeZone:'UTC',year:'numeric',month:'numeric',day:'numeric'});
   const lunar=['chinese','dangi','hebrew'].includes(c);
   const names={Tishri:"M01",Heshvan:"M02",Kislev:"M03",Tevet:"M04",Shevat:"M05","Adar I":"M05L",Adar:"M06","Adar II":"M06",Nisan:"M07",Iyar:"M08",Sivan:"M09",Tamuz:"M10",Av:"M11",Elul:"M12"};
   let n=0,bad=0,first=null;
   try {
    for(let y=2050;y>=1950;y--){
      const date=new Temporal.PlainDate(y,1,1,c);
      for(let m=1;m<=(lunar?date.monthsInYear:12);m++){
        const v=Temporal.PlainDate.from({calendar:c,year:date.year,month:m,day:lunar?30:31});
        const p=f.formatToParts(v.withCalendar('iso8601').toZonedDateTime('UTC').epochMilliseconds);
        const get=k=>p.find(x=>x.type===k)?.value;
        const month=get('month');
        const mc=names[month]??('M'+month.replace('bis','').padStart(2,'0')+(month.endsWith('bis')?'L':''));
        const same=+get('day')===v.day&& (lunar?+get(c==='hebrew'?'year':'relatedYear')===v.year&&mc===v.monthCode:+get('year')===(v.eraYear??v.year)&&+month===v.month);
        ++n;if(!same){++bad;first??=[y,m,String(v),v.year,v.monthCode,v.day,parts(p)]}
      }
    }
   }catch(e){return [c,n,bad,first,e.name,e.message]}
   return [c,n,bad,first];
 }
 const cross=typeof Temporal==='object'?['chinese','dangi','hebrew','buddhist','coptic','ethioaa','ethiopic','gregory','indian','islamic-civil','islamic-tbla','islamic-umalqura','japanese','persian','roc'].map(compare):null;
 return {chinese:calendar('chinese'),dangi:calendar('dangi'),offset,eras,leap,cross}
}

export function measuresampleLunarFields(g) {
  return [process.execPath,process.env.TEST262_TEMPORAL_NODE].map(exe=>{
    const body="import { sampleLunarFields as f } from "+JSON.stringify(import.meta.url)+";try{console.log(JSON.stringify({version:process.version,data:f(globalThis)}))}catch(e){console.log(JSON.stringify({version:process.version,error:String(e)}))}";
    return JSON.parse(execFileSync(exe,["--input-type=module","-e",body],{encoding:"utf8",timeout:30000,env:{...process.env,TZ:"UTC"}}));
  });
}
