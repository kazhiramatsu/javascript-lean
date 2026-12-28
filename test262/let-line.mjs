import assert from "node:assert/strict";
import { counters, instrument, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/if/let-block-with-newline.js",{"sha256":"f493ed8d9a13534d7e0e5923849af316328ef86b4c64355f9f9be017fe823f5a","enclosed":false,"write":false}],
  ["test/language/statements/if/let-identifier-with-newline.js",{"sha256":"c4994ce35f50ca389b400c9c517f0b899f9e7f8028780e0ad0a2319cde04869e","enclosed":false,"write":true}],
  ["test/language/statements/labeled/let-block-with-newline.js",{"sha256":"5e7e266863f651ece5d51bfc7e7053d6bdab35374bebe6c3f1461b4d1df5ffd3","enclosed":true,"write":false}],
  ["test/language/statements/labeled/let-identifier-with-newline.js",{"sha256":"2289ec33c5c37b317fbf76892150cb5b29ceedca2017704dd2af0a2b6f7a67cf","enclosed":true,"write":true}],
]);

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.equal(row.modes.length,1,path);
  const written = spec.write && !spec.enclosed;
  assert.ok(!("x" in ctx),path);
  assert.ok(!("let" in ctx),path);
  return output => {
    assert.equal(output,written ? 1 : undefined,path);
    const d = Object.getOwnPropertyDescriptor(ctx,"x");
    assert.equal(Boolean(d),written,path);
    if (d) {
      assert.equal(d.value,1,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,true,path);
    }
    assert.ok(!("let" in ctx),path);
    assert.ok(!("L" in ctx),path);
    // Supplementary effects only. The unmodified realm above establishes
    // actual unresolvable reference creation, not writes to an accessor.
    instrument(row,mode,spec,source,other => {
      const complete = counters(other,path,["x","let"],written ? [["set","x",1]] : []);
      return value => {
        assert.equal(value,output,path);
        complete();
      };
    });
  };
});
