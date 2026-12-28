import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/continue/labeled-continue.js",{"sha256":"d305cb480a52209936ebda938aa48d90b6fa436f7efdb214fd07fbe3aa0d3ba7","count":10,"probes":1}],
  ["test/language/statements/continue/nested-let-bound-for-loops-inner-continue.js",{"sha256":"835e4b3f198a12b1d76dace4232b1f1e10ab6c24283ce6d6c977a0f968255cef","count":20,"probes":1}],
  ["test/language/statements/continue/nested-let-bound-for-loops-labeled-continue.js",{"sha256":"462a157d0cd73f8b0e58bc5b4e1afbeb0f161b3d1b96d4e69810c0b9774db632","count":20,"probes":1}],
  ["test/language/statements/continue/nested-let-bound-for-loops-outer-continue.js",{"sha256":"968d21fbb577e26a96b71787c157a20f54b91e18c5a218ea446868219f8b3b3e","count":20,"probes":1}],
  ["test/language/statements/continue/no-label-continue.js",{"sha256":"b3aebd43b8233572ea5f43fec5611438c9a96bba977dd1e8aae71f1be808bae2","count":10,"probes":1}],
  ["test/language/statements/continue/shadowing-loop-variable-in-same-scope-as-continue.js",{"sha256":"cead949df02527227520857ce5f9dcade6f7cf372bfeb53d47a0ed274ee0874f","count":10,"probes":1}],
  ["test/language/statements/continue/simple-and-labeled.js",{"sha256":"bd145aa45ca549868b9e1712a612e41607613830efdd119aaf3a887eee4f1f50","count":10,"probes":1}],
]);

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const {count} = spec;
  const message = "The value of `count` is `" + count + "`";
  const checked = sameChecks(ctx,path,[[count,count,message]]);
  return output => {
    assert.equal(output,undefined,path);
    checked();
    bindings(ctx,path,["count","x","y","outer","label"],new Map([["count",count]]));
    instrument(row,mode,spec,source,other => {
      const events = [["set","count",0]];
      for (let n=0;n<count;++n) events.push(["get","count",n],["set","count",n+1]);
      events.push(["get","count",count]);
      // Any resolution of x or y in the global environment is an unexpected access.
      const complete = counters(other,path,["count","x","y"],events);
      return value => {
        assert.equal(value,undefined,path);
        complete();
      };
    });
  };
});
