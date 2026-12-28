import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A12_T1.js",{"sha256":"0534ad8c3b9babcf4ce2a66d3abae4bec07f732230b5855aa9e60992084adc2b","kind":"throw","visits":3}],
  ["test/language/statements/try/S12.14_A12_T2.js",{"sha256":"29fd4c84140e18d86ec0217a30a0c17afcb4af9aa3a4451fba6a4bd9f4d45171","kind":"continue","visits":18}],
  ["test/language/statements/try/S12.14_A12_T3.js",{"sha256":"f69bb5910876b3bac9adc700b6ff27c66ad7fd3d2461ca451b4e6d8ed69ba66e","kind":"break","visits":7}],
  ["test/language/statements/try/S12.14_A12_T4.js",{"sha256":"d919a9249929a6d7de4ff34d43285b0d7911586b8728ace653f17544c39c57f5","kind":"replace","visits":6}],
]);

const keys=["x","i","e","er1","ex1","c1","c2","c3","c4","c5","c6","c7",
  "fin","fin2","fin3","fin4","fin5","fin6","fin7"];

function plan(kind) {
  const values=new Map(),events=[];
  function set(key,value) { events.push(["set",key,value]); values.set(key,value); }
  function get(key) {
    assert.ok(values.has(key),key);
    events.push(["get",key,values.get(key)]);
    return values.get(key);
  }
  function loop(rounds,count,flag,before,increment,reverse) {
    if (before && flag) set(flag,0);
    if (count) set(count,0);
    if (!before && flag) set(flag,0);
    for (let j=0;j<rounds;j++) {
      set("x",String(j));
      if (count && increment) set(count,get(count)+1);
      if (flag) set(flag,1);
    }
    if (flag && !reverse) get(flag);
    if (count) get(count);
    if (flag && reverse) get(flag);
  }
  switch (kind) {
    case "throw":
      for (const key of ["0","1","2"]) { set("x",key); get("x"); }
      break;
    case "continue":
      loop(3,"i","fin",true,true);
      loop(3,"c2","fin2",false,true);
      loop(3,"c3","fin3",false,true,true);
      loop(3,null,"fin",true,false);
      loop(3,"c5",null,false,true);
      loop(3,"c6","fin6",false,true);
      break;
    case "break":
      for (let n=1;n<=7;n++) {
        const flag = n===1 ? "fin" : (n===5 || n===6) ? null : "fin"+n;
        loop(1,"c"+n,flag,false,n!==5);
      }
      break;
    case "replace":
      loop(3,"c1","fin",false,true);
      loop(3,"c2","fin2",false,true);
      break;
    default: assert.fail(kind);
  }
  return {values,events};
}

export const observer=makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path}=row;
  const {values,events}=plan(spec.kind);
  assert.equal(events.filter(([op,k]) => op==="set" && k==="x").length,spec.visits,path);
  for (const k of [...keys,"mycars"]) assert.equal(k in ctx,false,path);
  const passed=noFailure(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    passed();
    bindings(ctx,path,keys,values);
    bindings(ctx,path,["mycars"],new Map([["mycars",ctx.mycars]]));
    assert.ok(Array.isArray(ctx.mycars),path);
    assert.deepEqual(Object.keys(ctx.mycars),["0","1","2"],path);
    assert.equal(ctx.mycars.length,3,path);
    for (const [j,v] of ["Saab","Volvo","BMW"].entries()) assert.equal(ctx.mycars[j],v,path);
    instrument(row,mode,spec,source,other => {
      const complete=counters(other,path,values.keys(),events);
      return result => {
        assert.equal(result,undefined,path);
        complete();
      };
    });
  };
});
