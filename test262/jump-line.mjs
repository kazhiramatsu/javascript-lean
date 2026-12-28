import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/break/line-terminators.js",{"sha256":"0b36df0913b8b346d168321b46761ded9b39db6163722b8a635982ea0f4bfe21","again":false,"probes":4}],
  ["test/language/statements/continue/line-terminators.js",{"sha256":"13200d1d7657232d37856dc5ec2f29e759c1c2f4ea2d1f97e8bdaabb7b3a143e","again":true,"probes":4}],
]);

const codes = ["000A","000D","2028","2029"];

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const keyword = spec.again ? "continue" : "break";
  const calls = codes.map((code,i) => [2,2,"#"+(i+1)+": Since LineTerminator(U-"+code+
    ") between "+keyword+" and Identifier not allowed "+keyword+" evaluates without label"]);
  assert.equal(calls.length,spec.probes,path);
  const checked = sameChecks(ctx,path,calls);
  const labels = codes.map((_,i) => "FOR"+(i+1));
  return output => {
    assert.equal(output,undefined,path);
    checked();
    const expected = new Map([["i",2]]);
    if (spec.again) expected.set("j",2);
    bindings(ctx,path,["i","j",...labels],expected);
    instrument(row,mode,spec,source,other => {
      const events = [];
      for (const unused of codes) {
        events.push(["set","i",1],["get","i",1]);
        if (spec.again) events.push(["set","j",1],["get","j",1],
          ["get","j",1],["set","j",2],["get","j",2]);
        events.push(["get","i",1],["set","i",2],["get","i",2],
          ["get",spec.again ? "j" : "i",2]);
      }
      const end = counters(other,path,["i","j",...labels],events);
      return value => { assert.equal(value,undefined,path); end(); };
    });
  };
});
