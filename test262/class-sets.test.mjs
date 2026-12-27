import assert from "node:assert/strict";
import test from "node:test";
import { classSetCase, validateClassSets } from "./class-sets.mjs";

test("v-mode operands identify the exact helper and required features", () => {
  const root = "test/built-ins/RegExp/unicodeSets/generated/";
  const row = { path:root + "character-class-difference-string-literal.js",
    phase:"positive",type:null,modes:["sloppy","strict"],flags:[],includes:["regExpUtils.js"],
    harness:["assert.js","sta.js","regExpUtils.js"],features:["regexp-v-flag"] };
  validateClassSets(row);
  const property = root + "property-of-strings-escape-union-character.js";
  assert.equal(classSetCase(property),true);
  validateClassSets({...row,path:property,features:["regexp-unicode-property-escapes","regexp-v-flag"]});
  for (const patch of [{path:property},{path:root + "string-literal-complement-character.js"},
    {features:[]},{flags:["generated"]},{harness:row.harness.slice(0,2)},{modes:["strict"]}]) {
    assert.throws(() => validateClassSets({...row,...patch}));
  }
});
