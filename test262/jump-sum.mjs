import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/break/12.8-1.js",{"sha256":"46cc4cf6fe20a892ba14e71750ce22f4d048b0444751a48bb2b33f655bedbd68","again":false,"probes":1}],
  ["test/language/statements/continue/12.7-1.js",{"sha256":"348b77f5cf3f43b47045bf588d2e0bca45f656491bda6c13ce86bc5c399dbc68","again":true,"probes":1}],
]);

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const sum = spec.again ? 0 : 15;
  const stop = spec.again ? 11 : 6;
  const checked = sameChecks(ctx,path,[[sum,sum,"sum"]]);
  return output => {
    assert.equal(output,undefined,path);
    checked();
    bindings(ctx,path,["i","sum"],new Map([["i",stop],["sum",sum]]));
    instrument(row,mode,spec,source,other => {
      const events = [["set","sum",0],["set","i",1]];
      let carried = 0;
      for (let i=1;i<=stop;++i) {
        events.push(["get","i",i]);
        if (!spec.again) events.push(["get","i",i]);
        if (i === stop) break;
        if (!spec.again) {
          events.push(["get","sum",carried],["get","i",i],["set","sum",carried+i]);
          carried += i;
        }
        events.push(["get","i",i],["set","i",i+1]);
      }
      events.push(["get","sum",sum]);
      const complete = counters(other,path,["i","sum"],events);
      return value => { assert.equal(value,undefined,path); complete(); };
    });
  };
});
