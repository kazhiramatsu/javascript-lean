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

// Independently bind the entry and the six dependencies of the
// overlapping graphs. No pathname or source text becomes Lean syntax.
export function overlapReplay(template, id, count) {
  assert.ok(typeof id === "string" && /^Case[0-9]+$/.test(id));
  assert.equal(count, 7);
  const ids = Array.from({ length: count }, (_, i) => i);
  const readers = ids.map(i => {
    const name = '"' + id + "." + i + '.name"';
    const raw = '"' + id + (i ? "." + i : "") + '.raw"';
    const kind = i ? "Body" : "Root";
    const read = i ? "body" : "root";
    return [
      "def input" + i + " : Modules.File := ⟨include_str " + name + ", include_str " + raw + "⟩",
      "def tree" + i + " : ModuleOverlap." + kind + " := overlap" + kind + "% " + raw,
      "theorem read" + i + " : ModuleSourceBinding.Read.parse ModuleOverlap.Read." + read +
        " input" + i + " = some tree" + i + " := by kernel_rfl",
    ].join("\n");
  });
  const steps = ids.slice(1).map(i => "(.cons (ModuleSourceBinding.Read.parsed read" + i + ") ").join("") +
    ".nil" + ")".repeat(count - 1);
  return template.replace("READERS", readers.join("\n"))
    .replace("FILES", ids.map(i => "input" + i).join(", "))
    .replace("ENTRIES", ids.slice(1).map(i => "(input" + i + ".name,tree" + i + ")").join(", "))
    .replace("STEPS", steps);
}

// Eight separate parse proofs keep tokenization out of the kernel
// reduction that checks links, waiters and both Promise.all orders.
export function componentReplay(template, id, count) {
  assert.ok(typeof id === "string" && /^Case[0-9]+$/.test(id));
  const roles = [
    ["root","Root"], ["starter","Suspend"], ["append","Append"], ["join","Join"],
    ["append","Append"], ["middle","Consumer"], ["release","Append"], ["shared",null],
  ];
  assert.equal(count, roles.length);
  const readers = roles.map(([role,kind], i) => {
    const name = '"' + id + "." + i + '.name"';
    const raw = '"' + id + (i ? "." + i : "") + '.raw"';
    const lines = [
      "def input" + i + " : Modules.File := ⟨include_str " + name + ", include_str " + raw + "⟩",
    ];
    if (kind) lines.push("def tree" + i + " : ModuleComponent." + kind +
      ' := componentTree% "' + role + '" ' + raw);
    lines.push("theorem read" + i + " : ModuleSourceBinding.Read.parse ModuleComponent.Read." +
      role + " input" + i + " = some " + (kind ? "tree" + i : "()") + " := by kernel_rfl");
    return lines.join("\n");
  });
  return template.replace("READERS", readers.join("\n\n"))
    .replace("FILES", roles.map((_, i) => "input" + i).join(", "))
    .replace("STEPS", roles.map((_, i) => "(ModuleSourceBinding.Read.parsed read" + i + ")").join("\n    "));
}
