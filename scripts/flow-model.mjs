// One dependency graph for the embedded model, its theorem audit and
// the independent Lean regression files. Use --write after model changes.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath, pathToFileURL } from "node:url";
import { join } from "node:path";

const root = fileURLToPath(new URL("..", import.meta.url));
const read = file => readFileSync(join(root, file), "utf8");
const bridge = unit => /^(JFlow|JModel)/.test(unit);
const source = unit => read((bridge(unit) ? "jscert/" : "lean/") + unit + ".lean");
const model = ["FlowSpecs", "Test262Reflexivity"];

export function inventory(roots = model) {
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
  for (const unit of roots) visit(unit);
  return ordered;
}

function declarations(units) {
  const names = [];
  for (const unit of units.filter(name => name.startsWith("Flow") || bridge(name))) {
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
      "Conditions.fold", "Conditions.budget", "Conditions.check", "Conditions.defer",
      "Conditions.Depth", "Conditions.inspect", "Conditions.violation",
      "Conditions.Gate.allow", "Conditions.obligation", "Conditions.rows", "Conditions.file",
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
  for (const leaf of ["Verified.result", "Conditions.fold_sound", "Conditions.exact",
    "Conditions.fold_iff", "Conditions.bind", "Conditions.call", "Conditions.module_iff",
    "Conditions.depth_iff", "Conditions.Depth.unique", "Conditions.Depth.invoke",
    "Conditions.Depth.statement", "Conditions.check_mono", "Conditions.no_uniform",
    "Conditions.Fails.reached", "Conditions.Fails.locate", "Conditions.Fails.reject",
    "Conditions.check_iff", "Conditions.failed_iff", "Conditions.Gate.agrees",
    "Conditions.Policy.enforce_or_deny", "Conditions.Policy.denied_iff",
    "Conditions.Policy.first", "Conditions.Policy.unique", "Conditions.Policy.violated_iff",
    "Conditions.Counterexample.for_source", "Conditions.Counterexample.graph",
    "RequestInvariant.safe_iff", "Partial.valid_iff", "Partial.total_iff",
    "Partial.Valid.bind_iff", "Partial.safePath_iff", "Partial.Valid.spins_iff",
    "Partial.module_iff", "Partial.graph_iff", "Partial.Checked.counterexample",
    "Partial.Rows.checked", "Partial.Rows.withInvariant", "Partial.Local.statement",
    "Partial.GraphResult.target", "Partial.Local.namedCall", "Partial.compiled_body"])
    assert(names.includes("JsProof.Flow." + leaf));
  const audit = "-- Generated by scripts/flow-model.mjs --write.\nimport FlowSpecs\n\n"
    + names.map(name => "#print axioms " + name + "\n").join("");
  const block = /const MODEL: &\[Module\] = embedded!\(\n(?:    \w+,\n)+\);/;
  const file = "src/flow.rs";
  const driver = read(file);
  assert.match(driver, block);
  const embedded = driver.replace(block,
    "const MODEL: &[Module] = embedded!(\n    " + units.join(",\n    ") + ",\n);");
  // The optional model is loaded after the regular Flow audit. Require
  // all shared imports to come first and keep the two inventories disjoint.
  const optional = inventory(["JFlowDispute"]).filter(unit => !units.includes(unit));
  const shared = optional.filter(unit => !bridge(unit));
  const proofs = optional.filter(bridge);
  assert.deepEqual(optional, [...shared, ...proofs]);
  const extra = declarations(optional);
  assert.equal(new Set([...names, ...extra]).size, names.length + extra.length);
  for (const leaf of ["Analyze.automatic", "Require.checked", "Require.necessary",
    "Assembly.automatic", "Assembly.execution", "CallArguments.Procedure.called",
    "Frames.Calculation.iff", "Blocks.finish", "Locals.lookup", "Control.layered",
    "Journal.projection", "Journal.restored", "Journal.empty", "Pieces.advance",
    "Lexical.close", "NestedControl.branch_iff",
    "Bindings.assignment", "Bindings.stored", "Writes.assign_iff", "Modify.eager_iff",
    "Updates.update_iff", "Updates.discarded", "LogicalWrites.taken", "LogicalWrites.skipped",
    "ExpressionStmt.normal", "LinkCalls.strict_eager",
    "Effects.Checked.iff", "Effects.heap", "Effects.height", "Effects.Checked.next_iff",
    "Effects.updated", "Effects.skipped", "Effects.Arguments.length", "Effects.enter_iff",
    "Effects.initialized", "Effects.finish_iff", "Effects.inferred_iff",
    "Condition.Comparison.value", "Branches.pick_big", "Obligations.exact", "Obligations.reached",
    "CallPolicy.visited_iff", "CallPolicy.violation_iff", "CallPolicy.inspection_iff",
    "CallPolicy.denied_call", "CallPolicy.wrong_answer", "CallPolicy.Unary.test_iff",
    "CallPolicy.challenge", "CallPolicy.Unary.dispute"])
    assert(extra.includes("JsProof.JSCert.FlowBridge." + leaf));
  const integerAudit = "-- Generated by scripts/flow-model.mjs --write.\nimport JFlowDispute\n\n"
    + extra.map(name => "#print axioms " + name + "\n").join("");
  const region = /const INTEGER_MODEL: &\[Module\] = inference_modules! \{\n[\s\S]*?\n\};/;
  assert.match(embedded, region);
  const group = list => list.map(module => "        " + module + ",\n").join("");
  const both = embedded.replace(region,
    "const INTEGER_MODEL: &[Module] = inference_modules! {\n    lean [\n" + group(shared)
      + "    ]\n    jscert [\n" + group(proofs) + "    ]\n};");
  // Keep the syntax-only command on the transitive imports of the same
  // parser. It never consumes a user proof or an integer model.
  const readerFile = "src/flow_parse.rs";
  const reader = read(readerFile);
  assert.match(reader, block);
  const readerUnits = inventory(["FlowParseReport"]);
  const parsed = reader.replace(block,
    "const MODEL: &[Module] = embedded!(\n    " + readerUnits.join(",\n    ") + ",\n);");
  for (const [path, next] of [[file, both], [readerFile, parsed], ["lean/FlowAudit.lean", audit],
    ["lean/FlowIntegerAudit.lean", integerAudit]]) {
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
