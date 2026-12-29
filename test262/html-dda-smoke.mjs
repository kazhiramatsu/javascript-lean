import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { observeHTMLDDA, runHTMLDDA } from "./html-dda.mjs";

const plans = JSON.parse(readFileSync(new URL("./html-dda.json", import.meta.url), "utf8"));
const [path, { sha256 }] = Object.entries(plans)[0];
const row = {
  path, sha256, phase: "positive", harness: ["assert.js", "sta.js"],
  modes: ["sloppy", "strict"], features: ["IsHTMLDDA"], flags: [], includes: [],
};
function denied(change, mode, error) {
  assert.throws(
    () => runHTMLDDA({ row: { ...row, ...change }, source: "0;" }, new Map(), mode),
    error,
  );
}
denied({ path: "test/other.js" }, "sloppy", /unregistered IsHTMLDDA path/);
denied({}, "strict", /IsHTMLDDA source changed/);
denied({}, "other", assert.AssertionError);
denied({ features: [] }, "strict", assert.AssertionError);
denied({ flags: ["async"], harness: [...row.harness, "doneprintHandle.js"] }, "strict", assert.AssertionError);
denied({ includes: ["testTypedArray.js"], harness: [...row.harness, "testTypedArray.js"] }, "sloppy", assert.AssertionError);
denied({ phase: "parse" }, "strict", assert.AssertionError);

// Valid metadata for the one direct-eval path does not authorize another
// body. This denial occurs before a child can be started.
const [evalPath, evalPlan] = Object.entries(plans).find(([,item]) => item.profile === "htmlDDANullish");
denied({ path:evalPath, sha256:evalPlan.sha256 }, "strict", /IsHTMLDDA source changed/);
const observed = observeHTMLDDA();
assert.deepEqual(observed, {
  action: "probe", verified: true, constructible: false, rejectedOther: true,
  rejectedNew: true, supported: [1, 1, 1],
});
console.log(JSON.stringify(observed));
