import assert from "node:assert/strict";
import test from "node:test";
import {
  regExpBufferDifferences, regExpBufferProfiles, regExpBufferMessage,
  regExpBufferProfile, validateRegExpBuffer, validateRegExpBufferSyntax,
} from "./regexp-buffer-review.mjs";

const sample = {
  "path": "test/built-ins/RegExp/buffer-boundaries/slash-lower-case-z-matches-end-of-buffer-v-mode.js",
  "sha256": "455662f1955cfba1cf7699d5f6deac902fd64dccafafec853dfaeb02cea69d53",
  "phase": "positive",
  "type": null,
  "flags": [],
  "modes": [
    "sloppy",
    "strict"
  ],
  "features": [
    "regexp-buffer-boundaries",
    "regexp-lookbehind",
    "regexp-v-flag"
  ],
  "includes": [],
  "harness": [
    "assert.js",
    "sta.js"
  ]
};

test("permit exactly the pinned buffer forms, independent of the quantifier negatives", () => {
  assert.equal(new Set(regExpBufferDifferences).size,8);
  assert.equal(new Set(regExpBufferProfiles).size,4);
  for (const profile of regExpBufferProfiles) {
    assert.equal(regExpBufferDifferences.filter(path => regExpBufferProfile(path) === profile).length,2);
  }
  const other = "test/built-ins/RegExp/buffer-boundaries/syntax/quantifier-v-mode.js";
  assert.equal(regExpBufferProfile(other),undefined);
  assert.throws(() => regExpBufferMessage(other));
  assert.equal(regExpBufferMessage(sample.path),"Invalid regular expression: /x\\z/v: Invalid escape");
  validateRegExpBuffer(sample,"regExpBufferEnd");
  assert.throws(() => validateRegExpBuffer(sample,"regExpBufferFinal"));
  for (const patch of [{path:other},{features:sample.features.slice(0,-1)},
    {modes:["sloppy"]},{flags:["noStrict"]},{includes:["propertyHelper.js"]},
    {harness:["sta.js"]},{sha256:"0".repeat(64)},{phase:"parse"}]) {
    assert.throws(() => validateRegExpBuffer({...sample,...patch}));
  }
});

test("require both grammars, forms, positive controls and complete failure observations", () => {
  const matrix = [];
  for (const mode of ["u","v"]) {
    const rows = [["^q$","q",true],["^q$","x",false],["\\A","q"],["\\z","q"],["\\Z","q\n"],
      ["\\Aq\\Z","q\n"],["q\\z","q"],["\\Aq","q"],["q\\Z","q"],["q\\z","q\n"]];
    for (const [pattern,input,value] of rows) {
      for (const form of ["literal","constructor"]) {
        const status = value !== undefined ? {value} :
          {error:"SyntaxError",message:"Invalid regular expression: /" + pattern + "/" + mode + ": Invalid escape"};
        matrix.push({mode,pattern,input,form,...status});
      }
    }
  }
  assert.deepEqual(validateRegExpBufferSyntax(matrix),{probes:40,unsupported:32});
  assert.throws(() => validateRegExpBufferSyntax(matrix.slice(0,-1)));
  for (const [i,patch] of [[0,{value:false}],[4,{form:"constructor"}],
    [6,{error:"TypeError"}],[26,{mode:"u"}],[37,{message:"Invalid escape"}],
    [39,{pattern:"q\\Z"}]]) {
    const altered = matrix.slice();
    altered[i] = {...matrix[i],...patch};
    assert.throws(() => validateRegExpBufferSyntax(altered));
  }
});
