// One dependency graph for the embedded model, its theorem audit and
// the independent Lean regression files. Use --write after model changes.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath, pathToFileURL } from "node:url";
import { join } from "node:path";

const root = fileURLToPath(new URL("..", import.meta.url));
const read = file => readFileSync(join(root, file), "utf8");
const source = unit => read("lean/" + unit + ".lean");
const model = ["FlowSpecs", "Test262Reflexivity"];

export function inventory() {
  const ordered = [];
  const visiting = new Set();
  function visit(unit) {
    if (/^(?:Init|Lean|Std)(?:[.]|$)/.test(unit) || ordered.includes(unit)) return;
    assert.match(unit, /^[A-Za-z][A-Za-z0-9_]*$/);
    assert(!visiting.has(unit), "cyclic import " + unit);
    visiting.add(unit);
    for (const [,dep] of source(unit).matchAll(/^(?:public )?import (\w[\w.]*)/gm)) visit(dep);
    visiting.delete(unit);
    ordered.push(unit);
  }
  for (const unit of model) visit(unit);
  return ordered;
}

function declarations(units) {
  const names = [];
  for (const unit of units.filter(name => name.startsWith("Flow"))) {
    const scopes = [];
    for (const line of source(unit).split("\n")) {
      const scope = /^(namespace|section|end) (\S+)$/.exec(line);
      if (scope) {
        if (scope[1] === "end") assert.equal(scopes.pop().name, scope[2], unit);
        else scopes.push({ name: scope[2], namespace: scope[1] === "namespace" });
      }
      const decl = /^\s*(?:@\[[^\]]*\]\s+)?(?:protected )?(?:theorem|lemma)\s+(\S+)/.exec(line);
      if (decl) {
        const prefix = scopes.filter(s => s.namespace).map(s => s.name);
        names.push([...prefix, decl[1]].join("."));
      }
    }
    assert.equal(scopes.length, 0, unit);
  }
  return names;
}

export function sync(write = false) {
  const units = inventory();
  const names = [
    ...["parse", "primitiveBinary", "eval", "exec", "expand", "execute", "run",
      "VM.step", "guarded", "admissible", "Body", "CorrectCall", "ModuleResult",
      "Graph.read", "Graph.link", "Graph.program", "GraphResult", "Act.intrinsicCall",
      "ObjectMethod.parse", "Transfer.perform", "Transfer.assign", "Defs.toFields",
      "Defs.one", "Defs.many", "Defs.descriptor", "Defs.descriptors",
      "Module.initialHeap", "Module.callableAt", "Module.nativeAt", "isArray",
      "Module.callableIn", "closureAt", "Env.share", "Env.advance", "Env.read", "Env.write",
      "Closure.allocate", "Closure.enter", "CallableMeets", "fieldValue",
      "Lexical.prepare", "Lexical.header", "Module.reference", "Act.reserve",
      "Act.initLexical", "Env.assignment", "Closure.surface", "Module.opaqueFunction",
      "Act.hiddenFunctionKey", "Act.inheritedMethod", "Module.functionMethod",
      "Module.Native.execute", "Forward.provide", "Forward.collect", "Forward.run",
      "Forward.applyWith", "Forward.active", "Forward.reference", "Forward.referenceApply",
      "Forward.Profile.arrayLike", "Forward.reflect", "reflectApply",
      "Act.newTarget", "Env.targetFrame", "Module.registry", "Module.functionObject",
      "Construction.classify", "Construction.route", "Construction.resolve",
      "Construction.allocate", "Construction.call", "Construction.build",
      "Construction.direct", "Construction.reflect", "reflectConstruct",
      "Construction.initializeBody", "Construction.enter", "Construction.Meets",
      "Screen.expandWith", "Screen.compute", "Screen.localOnly", "Screen.observe",
      "Act.thisValue", "Env.thisSlot", "Env.current", "Env.derivedFrame", "superRef",
      "Act.special", "Act.extraProperty", "Act.superReadAt", "Act.superWriteAt",
      "Act.writeReceiver", "Act.objectProto", "Act.objectSetProto", "Module.functionProto",
      "Closure.callCode", "Heritage.resolve", "Heritage.define", "Heritage.collect",
      "Heritage.defineMembers", "Heritage.pair", "Heritage.save", "Heritage.addFields",
      "Heritage.bindReceiver", "Heritage.forward", "Heritage.active", "Heritage.callSuper",
      "Heritage.base", "Heritage.derived", "Heritage.finishDerived", "Heritage.fields",
      "Brand.lookup", "Brand.find", "Brand.put", "Brand.owner", "Brand.install",
      "Brand.installAll", "Brand.readAt", "Brand.writeAt", "Brand.has",
      "Heritage.expose", "Heritage.collectPrivate", "Heritage.merge", "Heritage.addField",
      "Brand.Profile.Related", "Brand.Profile.Agrees", "Brand.Profile.call",
      "Heritage.Sampling.explicit", "Heritage.Sampling.implicitCall",
      "ArrayStore.modify", "ArrayStore.fresh", "Callback.execute", "Callback.opsFor",
      "Callback.Algorithm.execute", "Callback.active", "Callback.Profile.hooks",
      "Callback.Profile.execute", "Callback.Profile.bounded", "Callback.Profile.reference"]
      .map(n => "JsProof.Flow." + n),
    ...declarations(units),
  ];
  assert.equal(new Set(names).size, names.length);
  assert(names.includes("JsProof.Flow.Verified.result"));
  const audit = "-- Generated by scripts/flow-model.mjs --write.\nimport FlowSpecs\n\n"
    + names.map(name => "#print axioms " + name + "\n").join("");
  const block = /const MODEL: &\[Module\] = embedded!\(\n(?:    \w+,\n)+\);/;
  const file = "src/flow.rs";
  const driver = read(file);
  assert.match(driver, block);
  const embedded = driver.replace(block,
    "const MODEL: &[Module] = embedded!(\n    " + units.join(",\n    ") + ",\n);");
  for (const [path, next] of [[file, embedded], ["lean/FlowAudit.lean", audit]]) {
    if (write) writeFileSync(join(root, path), next);
    else assert.equal(read(path), next, path + " is stale. Run node scripts/flow-model.mjs --write");
  }
  return { modules: units, declarations: names };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  assert([undefined, "--write"].includes(process.argv[2]) && process.argv.length <= 3);
  const { modules, declarations } = sync(process.argv[2] === "--write");
  console.log("Flow model", modules.length, "modules,", declarations.length, "audit entries");
}
