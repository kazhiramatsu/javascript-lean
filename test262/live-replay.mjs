// One kernel reduction per file leaves only the checked syntax trees in
// the reduction of the execution. File names and bodies are always data.
import assert from "node:assert/strict";

export function liveReplay(template, id, count) {
  assert.ok(typeof id === "string" && /^Case[0-9]+$/.test(id));
  assert.ok(Number.isSafeInteger(count) && count > 0);
  const ids = Array.from({ length: count }, (_, i) => i);
  const readers = ids.map(i => {
    const stem = id + "." + i;
    const name = '"' + stem + '.name"';
    const raw = '"' + (i ? stem : id) + '.raw"';
    return [
      "def input" + i + " : Modules.File := ⟨include_str " + name + ", include_str " + raw + "⟩",
      "def tree" + i + " : ModuleLive.UnitSource := liveUnit% " + name + " " + raw,
      "theorem read" + i + " : ModuleLive.Parse.one input" + i + " = some tree" + i + " := by kernel_rfl",
    ].join("\n");
  });
  const steps = ids.map(i => "(ModuleLive.prepend_parse read" + i + " ").join("") +
    "ModuleLive.read_nil" + ")".repeat(count);
  return template.replace("READERS", readers.join("\n"))
    .replaceAll("REST", ids.slice(1).map(i => "input" + i).join(", "))
    .replace("UNITS", ids.map(i => "tree" + i).join(", "))
    .replace("STEPS", steps);
}
