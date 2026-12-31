import { observeOrder } from "./temporal-duration-order.mjs";

const root = "test/built-ins/Temporal/Duration/compare/";
const order = [[0,0,0],[1,0,-1],[0,1,1],[2,2,0],[3,2,1],[2,3,-1],[2,1,-1],[0,3,1]];
const signed = [false,true].flatMap(calendar=>[5,-5].flatMap(unit=>[5,4].map(minutes=>
  [...Array(4).fill(calendar ? unit : 0),unit,Math.sign(unit)*minutes,unit,unit,unit,unit])));
const near = [[1],[0,12],[0,0,5],[0,0,0,42]].flatMap(v=>[v,[...v,...Array(9-v.length).fill(0),1]]);

const plans = new Map([
  ["basic", [signed,[
    ...order,[4,5,null],...order.map(([a,b,n])=>[a+4,b+4,n,"sameValue","2017-01-01"])
  ]]],
  ["calendar-possibly-required", [near,[0,2,4,6].flatMap(i=>[
    [i,i+1,i === 6 ? -1 : null],[i,i+1,-1,"sameValue","2021-12-15"]
  ])]],
  ["relativeto-month", [[[0,1],[0,0,0,30]],[
    [0,1,0,"sameValue","2018-04-01"],[0,1,1,"sameValue","2018-03-01"],
    [0,1,-1,"sameValue","2018-02-01"]
  ]]],
  ["relativeto-year", [[[1],[0,0,0,365]],[
    [0,1,0,"sameValue","2017-01-01"],[0,1,1,"sameValue","2016-01-01"]
  ]]]
]);

export function calendarOrderSite(path) {
  if (!path.startsWith(root) || !path.endsWith(".js")) return;
  const plan = plans.get(path.slice(root.length,-3));
  if (plan) return {profile:"temporalCalendarOrder",features:["Temporal"],plan};
}

export function observeCalendarOrder({path},script,ctx) {
  return observeOrder(path,script,ctx,calendarOrderSite(path).plan);
}
