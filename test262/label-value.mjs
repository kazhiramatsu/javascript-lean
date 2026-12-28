import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/labeled/value-await-non-module-escaped.js",{"sha256":"df88988532cf6ea260d3299673c938529114d5d5d440352b7166766fa4392f55","name":"await","escaped":true}],
  ["test/language/statements/labeled/value-await-non-module.js",{"sha256":"606f6d76ab554e6b6db1c9a02f60ae177e2ff24e4a65ca28d320087d7a9befa2","name":"await","escaped":false}],
  ["test/language/statements/labeled/value-yield-non-strict-escaped.js",{"sha256":"07063e8578f13038d581aa97a6d8e94b48298fa4b289f0bb5782e0b862ab2f04","name":"yield","escaped":true}],
  ["test/language/statements/labeled/value-yield-non-strict.js",{"sha256":"be8ae0d296fd6d1c2f359e238c256bcefc89f05067d187ac7975f914ad16105c","name":"yield","escaped":false}],
]);

function labelled(name) {
  const selected = new Map([...cases].filter(([,s]) => s.name === name));
  return makeObserver(selected,(ctx,row,mode,spec) => {
    const {path} = row;
    if (name === "yield") {
      assert.equal(row.modes.length,1,path);
      assert.equal(mode,"sloppy",path);
    }
    assert.ok(!(spec.name in ctx),path);
    return output => {
      assert.equal(output,1,path);
      assert.ok(!(spec.name in ctx),path);
    };
  });
}

export const observer = labelled("await");
export const yieldObserver = labelled("yield");
