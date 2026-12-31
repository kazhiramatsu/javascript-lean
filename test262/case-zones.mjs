import {execFileSync} from "node:child_process";

function probe() {
  const africa="Abidjan Algiers Bissau Cairo Casablanca Ceuta El_Aaiun Johannesburg Juba Khartoum Lagos Maputo Monrovia Nairobi Ndjamena Sao_Tome Tripoli Tunis Windhoek".split(" ");
  const america=["Adak","Anchorage","Araguaina","Argentina/Buenos_Aires","Buenos_Aires"];
  const ids=[...africa.map(x=>"Africa/"+x),...america.map(x=>"America/"+x)];
  const primary=Intl.supportedValuesOf("timeZone");
  function zone(k) {
    try{return new Intl.DateTimeFormat("en",{timeZone:k}).resolvedOptions().timeZone;}
    catch(e){return [e.name,e.message];}
  }
  return [process.version,primary.length,ids.map(x=>[x,primary.includes(x),zone(x),zone(x.toUpperCase()),zone(x.toLowerCase())])];
}

export function sampleCaseZones() {
  return [probe(),JSON.parse(execFileSync(process.env.TEST262_TEMPORAL_NODE,[
    "-e","console.log(JSON.stringify(("+probe.toString()+")()))"],{encoding:"utf8"}))];
}
