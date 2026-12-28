import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/break/S12.8_A9_T1.js",{"sha256":"99ed5f5e2c640a351a6879bf84f2a651300ef76454ddb9f57a5571e281868e5b","x":1,"named":true}],
  ["test/language/statements/break/S12.8_A9_T2.js",{"sha256":"3828840c4b13e74a1d7d158ef458b6251b5d24b57d017d69ff713474fd5fa133","x":1,"named":false}],
  ["test/language/statements/continue/S12.7_A9_T1.js",{"sha256":"667e495f8dae6f81bea103649606c16e17493c67507f88372de079140621496e","x":10,"named":true}],
  ["test/language/statements/continue/S12.7_A9_T2.js",{"sha256":"fac8872b74772297b62b759d3ede6afeb01bf0db92670f2f5dadf83b1273dc9f","x":10,"named":false}],
]);

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  return output => {
    assert.equal(output,undefined,path);
    clean();
    bindings(ctx,path,["x","y","e","FOR"],new Map([["x",spec.x],["y",0]]));
    instrument(row,mode,spec,source,other => {
      const events = [["set","x",0],["set","y",0]];
      for (let n=0;n<spec.x;++n) {
        events.push(["get","x",n],["set","x",n+1],["get","x",n+1]);
      }
      events.push(["get","x",spec.x]);
      const end = counters(other,path,["x","y"],events);
      return value => { assert.equal(value,undefined,path); end(); };
    });
  };
});
