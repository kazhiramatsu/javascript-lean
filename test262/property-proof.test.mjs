import assert from "node:assert/strict";
import test from "node:test";
import { alphabet, engineIntervals, restore } from "./property-cross-check.mjs";
import { compare, scripts, subtract, union } from "./property-ucd.mjs";
import { changedProperty, firstChange, propertyFiles, propertyObservation,
  propertyReplay, validateProperty } from "./property-proof.mjs";

const root = "test/built-ins/RegExp/property-escapes/generated/";
const row = { path: root + "ASCII.js", phase: "positive", type: null, flags: [],
  modes: ["sloppy","strict"], features: ["regexp-unicode-property-escapes"],
  includes: ["regExpUtils.js"], harness: ["assert.js","sta.js","regExpUtils.js"] };

test("property lookup has distinct fresh scripts, set changes and stable names", () => {
  const fresh = propertyFiles("parse SyntaxError"), changes = propertyFiles("Test262Error");
  assert.equal(fresh.length,8);
  assert.equal(changes.length,71);
  assert.equal(new Set([...fresh,...changes]).size,79);
  assert.equal(propertyObservation(root + "Script_-_Beria_Erfe.js"),"parse SyntaxError");
  assert.equal(propertyObservation(root + "General_Category_-_Unassigned.js"),"Test262Error");
  assert.equal(changedProperty(row.path),false);
  assert.equal(propertyObservation(row.path),undefined);
  assert.throws(() => propertyFiles("accepted"));
  validateProperty(row);
  for (const other of [{ path: root + "space.js" },{ flags: ["onlyStrict"] },
    { modes: ["sloppy"] },{ phase: "runtime" },{ type: "SyntaxError" },
    { features: [] },{ includes: [] },{ harness: ["assert.js","sta.js"] }]) {
    assert.throws(() => validateProperty({ ...row, ...other }));
  }
});

test("the first changed symbol follows the supplied UTF-16 text across surrogate boundaries", () => {
  const ranges = [[0,0],[65,66],[0xd800,0xd800],[0x10000,0x10000]];
  assert.deepEqual(firstChange("C𐀀A",ranges),{ symbol: "𐀀", point: "U+010000" });
  assert.deepEqual(firstChange("C\ud800A",ranges),{ symbol: "\ud800", point: "U+00D800" });
  assert.deepEqual(firstChange("CB\0",ranges),{ symbol: "B", point: "U+000042" });
  assert.throws(() => firstChange("𐀁C",ranges));
});

test("splitting a property proposal preserves even untrusted text in data files only", () => {
  const many = Array.from({length: 201},(_,i) => "0x" + i.toString(16).toUpperCase().padStart(6,"0"));
  const block = (name,points,ranges) => "\nconst " + name + " = buildString({\n  loneCodePoints: [" +
    points + "],\n  ranges: [" + ranges + "]\n});\nBAD_SOURCE\n";
  const body = "\n" + block("matchSymbols","\n    " + many.join(",\n    ") + "\n  ","") +
    block("nonMatchSymbols","","\n    [0x000080, 0x10FFFF]\n  ");
  const saved = new Map();
  const result = propertyReplay("SLOT\nSEGMENTS","Case72",row,body,(p,s) => {
    assert.match(p,/^Case72\.[A-Za-z0-9]+\.slice$/);
    assert.ok(!saved.has(p));
    saved.set(p,s);
  });
  assert.equal([...saved.values()].join(""),body);
  assert.match(result,/^\d+\n/);
  assert.ok(result.includes("Spelling.join") && result.includes("includedSingle192"));
  assert.ok(!result.includes("BAD_SOURCE") && !result.includes("0x000080"));
  assert.throws(() => propertyReplay("SLOT","Case72/..",row,body,() => {}));
  assert.throws(() => propertyReplay("SLOT","Case72",row,body.slice(0,12),() => {}));
});

test("inclusive interval algebra handles nested replacements and split endpoints", () => {
  const a = [[0,4],[6,9],[14,18]];
  const b = [[0,0],[2,6],[9,9],[11,11],[14,18],[20,22]];
  assert.deepEqual(subtract(a,b),[[1,1],[7,8]]);
  assert.deepEqual(subtract(b,a),[[5,5],[11,11],[20,22]]);
  assert.deepEqual(union([...b,...a]),[[0,9],[11,11],[14,18],[20,22]]);
  assert.deepEqual(compare([{ names: ["X"], intervals: a }],[{ names: ["X"], intervals: b }]),
    [{ names: ["X"], add: subtract(b,a), remove: subtract(a,b) }]);
});

test("equal long and short names keep their two independent calls", () => {
  const [a,b] = scripts([["0041","Ahom"]],[],[["Ahom","Ahom"],["Zzzz","Unknown"]]);
  assert.deepEqual(a.names,["Script=Ahom","Script=Ahom","sc=Ahom","sc=Ahom"]);
  assert.deepEqual(b.names,["Script_Extensions=Ahom","Script_Extensions=Ahom","scx=Ahom","scx=Ahom"]);
});

test("explicit Script_Extensions replace default membership even if a primary script is absent", () => {
  const result = scripts([["0000..0004","First"],["0006","Second"]],
    [["0001","S"],["0003","F S"]],[["F","First"],["S","Second"],["Zzzz","Unknown"]]);
  const get = name => result.find(r => r.names.includes(name)).intervals;
  assert.deepEqual(get("Script=First"),[[0,4]]);
  assert.deepEqual(get("scx=F"),[[0,0],[2,4]]);
  assert.deepEqual(get("scx=S"),[[1,1],[3,3],[6,6]]);
  assert.deepEqual(get("Script_Extensions=Unknown"),[[5,5],[7,0x10ffff]]);
});

test("engine reconstruction separates surrogate halves and positions astral matches by code point", () => {
  const blocks = alphabet([[65,66],[0xd800,0xdbff],[0xdc00,0xdfff],[65536,65540]]);
  assert.deepEqual(engineIntervals("ASCII",blocks),[[65,66]]);
  assert.deepEqual(engineIntervals("Surrogate",blocks),[[0xd800,0xdfff]]);
  assert.deepEqual(engineIntervals("Any",blocks),[[65,66],[0xd800,0xdfff],[65536,65540]]);
  assert.deepEqual(restore({ names: ["ASCII"], add: [[67,67]], remove: [[65,65]] },blocks),
    { names: ["ASCII"], intervals: [[66,67]] });
  assert.throws(() => restore({ names: ["ASCII"], add: [[65,66]] },blocks));
  assert.throws(() => restore({ names: ["ASCII"], remove: [[68,68]] },blocks));
  assert.throws(() => alphabet([[0xd800,0xdfff]]));
  assert.throws(() => alphabet([[65535,65536]]));
});
