import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/continue/labeled-continue-label-set-nested.js",{"sha256":"111823eac021346942fd54fc229c75e5f8c408e7f6b812db817249802fa07eec","nested":true,"probes":3}],
  ["test/language/statements/continue/labeled-continue-label-set.js",{"sha256":"5bc0c5fe0d1c3eb3b742e31b068cd69c7c933c4c6eef4c8fab251b93f39b416a","nested":false,"probes":8}],
]);

const nestedChecks = [
  [3,3,"count"],
  [2,2,"i"],
  [6,6,"continue to the first label of each of two nested label sets"]
];
const directChecks = [
  [3,3,"for, continue to the first label"],
  [3,3,"for, continue to the first label: final i"],
  [3,3,"for, continue to the second label"],
  [3,3,"for, continue to the middle of three labels"],
  [3,3,"while, continue to the first label"],
  [3,3,"do-while, continue to the first label"],
  [3,3,"for-in, continue to the first label"],
  [3,3,"for-of, continue to the first label"]
];

function events(nested) {
  const log = [];
  const get = (x,n) => log.push(["get",x,n]);
  const set = (x,n) => log.push(["set",x,n]);
  const bump = (x,n) => { get(x,n); set(x,n+1); };
  function init() {
    set("count",0);
    set("i",0);
  }
  if (nested) {
    init();
    for (let i=0;i<3;i++) {
      get("i",i);
      bump("count",i);
      get("i",i);
      if (i !== 0) get("i",i);
      if (i !== 2) bump("i",i);
    }
    get("count",3);
    get("i",2);
    init();
    for (let i=0;i<3;i++) {
      get("i",i);
      set("j",0);
      for (let j=0;j<2;j++) {
        get("j",j);
        bump("count",2*i+j);
        get("j",j);
        if (j === 0) bump("j",j);
      }
      bump("i",i);
    }
    get("i",3);
    get("count",6);
  } else {
    for (let k=0;k<5;k++) {
      init();
      for (let i=0;i<3;i++) {
        if (k !== 4) get("i",i);
        if (k < 3) {
          bump("count",i);
          bump("i",i);
        } else {
          bump("i",i);
          bump("count",i);
        }
        if (k === 4) get("i",i+1);
      }
      if (k !== 4) get("i",3);
      get("count",3);
      if (k === 0) get("i",3);
    }
    for (const name of ["key","value"]) {
      set("count",0);
      for (let k=0;k<3;k++) {
        set(name,name === "key" ? "xyz"[k] : 0);
        bump("count",k);
      }
      get("count",3);
    }
  }
  return log;
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const checked = sameChecks(ctx,path,spec.nested ? nestedChecks : directChecks);
  const clean = noFailure(ctx,path);
  const final = spec.nested
    ? new Map([["count",6],["i",3],["j",1]])
    : new Map([["count",3],["i",3],["key","z"],["value",0]]);
  return output => {
    assert.equal(output,undefined,path);
    checked();
    clean();
    bindings(ctx,path,["i","j","count","key","value","a","b","c","d"],final);
    instrument(row,mode,spec,source,other => {
      const complete = counters(other,path,final.keys(),events(spec.nested));
      return value => {
        assert.equal(value,undefined,path);
        complete();
      };
    });
  };
});
