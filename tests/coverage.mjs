// Check the published denominator, references and example IDs against
// the actual constructor names and measured transitions.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const machine = readFileSync("lean/Machine.lean", "utf8");
const tags = ["Step", "Arithmetic"].flatMap(name => {
  const start = machine.indexOf("inductive " + name + " ");
  assert.ok(start >= 0);
  const definition = machine.slice(start, machine.indexOf("\n\n", start));
  return Array.from(definition.matchAll(/^  \| (\w+)\b/gm), match => match[1]);
});
const report = JSON.parse(readFileSync(process.argv[2], "utf8"));
const observations = new Map(report.observations.map(row => [row.id, row]));
const registry = readFileSync("docs/design/javascript-lean/rules.md", "utf8");
const listed = [];
for (const row of registry.split("\n").filter(line => line.startsWith("| `"))) {
  const [, name, section, , example] = row.split("|").map(field => field.trim().replaceAll("`", ""));
  assert.match(section, /^\[[\d.]+\]\(https:\/\/262\.ecma-international\.org\/16\.0\/#sec-[\w-]+\)$/);
  assert.ok(observations.get(example)?.rules.includes(name), name + " absent in " + example);
  listed.push(name);
}
assert.deepEqual(listed.sort(), tags.sort());
assert.deepEqual(report.rules.exercised.toSorted(), tags);
