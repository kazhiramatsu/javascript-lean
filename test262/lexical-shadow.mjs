import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/const/syntax/const-outer-inner-let-bindings.js",{"sha256":"e9e49744aaac589289858bea193ed806ca71b28ee254cbbca2eea4ce19e8e0ec","kind":"constLoop","probes":4}],
  ["test/language/statements/const/syntax/const.js",{"sha256":"cff2be796d2c320d9fa80bd6bbc2ce4ae7051af6c9856425f0e5152aa6f49a9b","kind":"constBlock","probes":2}],
  ["test/language/statements/let/syntax/let-outer-inner-let-bindings.js",{"sha256":"d60463e7c1b2a70a3230233a7b910c5a2ecf9415c6fc85173d4b4e1265db8268","kind":"letLoop","probes":4}],
  ["test/language/statements/let/syntax/let.js",{"sha256":"a139d59945d40ecd66a15c6314c1b68b83466e4fc54b8e031f69579eec07c780","kind":"letBlock","probes":3}],
]);

function expected(kind) {
  switch (kind) {
    case "constLoop":
    case "letLoop":
      return [["inner_x","inner_y","outer_x","outer_y"],[["x","outer_x"],["y","outer_y"]]];
    case "constBlock": return [[4,1],[["z",4]]];
    case "letBlock": return [[undefined,2,undefined],[["x",undefined],["y",2]]];
    default: throw new Error("Unexpected lexical shadow case");
  }
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const [values,lexical] = expected(spec.kind);
  const exported = spec.kind === "constLoop";
  const globals = new Map(exported ? [["i",1]] : []);
  assert.equal(values.length,spec.probes,path);
  const complete = sameChecks(ctx,path,values.map(x => [x,x]));
  return result => {
    assert.equal(result,undefined,path);
    complete();
    bindings(ctx,path,["x","y","z","i"],globals);
    for (const [name,value] of lexical) {
      assert.equal(new Script(name).runInContext(ctx,{timeout:1000}),value,path);
    }
    if (spec.kind === "letLoop" || exported) {
      const events = exported
        ? [["set","i",0],["get","i",0],["get","i",0],["set","i",1],["get","i",1]]
        : [];
      instrument(row,mode,spec,source,other => {
        const seen = counters(other,path,["i"],events);
        return value => {
          assert.equal(value,undefined,path);
          seen();
        };
      });
    }
  };
});
