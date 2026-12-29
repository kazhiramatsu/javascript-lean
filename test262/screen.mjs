// A manual discovery job. Its JSON is deliberately not a worker receipt.
// Only the pinned inventory and source files in the checkout are inputs.
import assert from "node:assert/strict";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { checkScheduled } from "../tests/lean.mjs";
import { importNames, imports, modelImport, schedule, slots } from "../tests/lean-schedule.mjs";
import { inventory, pin, project, sha256 } from "./inventory.mjs";

const read = name => readFileSync(join(project, name), "utf8");
const json = name => JSON.parse(read("test262/" + name + ".json"));
const allowed = new Set(["prefix", "lex", "syntax", "execution", "selected"]);
const equal = (a, b) => a.length === b.length && a.every((x,i) => x === b[i]);

export function screenName(input) {
  const match = /^screen\/([A-Za-z][A-Za-z0-9]{0,63})$/.exec(input);
  assert.ok(match && match[0] === input, "expected screen/Name");
  return match[1];
}

export function screenRows(files, config, skip) {
  assert.ok(config.prefixes.length && config.prefixes.every(p => p.startsWith("test/") && p.endsWith("/")));
  return Array.from(files.values()).filter(row => !skip.has(row.path) && row.phase === "positive" &&
    config.prefixes.some(p => row.path.startsWith(p)) && equal(row.flags, config.flags) &&
    equal(row.includes, config.includes) && !row.features.includes("cross-realm"));
}

// Only follow local model modules. Let Lean resolve its library imports.
export function screenImports(text, source) {
  const ordered = [], active = new Set(), seen = new Set();
  function visit(name) {
    if (seen.has(name)) return;
    const file = source(name);
    if (file === undefined) {
      assert.ok(!modelImport(name),"missing model module " + name);
      return;
    }
    assert.ok(!active.has(name), "cyclic import " + name);
    active.add(name);
    for (const other of importNames(file)) visit(other);
    active.delete(name);
    seen.add(name);
    ordered.push(name);
  }
  for (const name of importNames(text)) visit(name);
  return ordered;
}

// Include the audits of the modules named by each selected replay basis.
// Their tests can require extra imports, outside the proof batch itself.
export function screenBuilds(roots, groups, read, source) {
  const texts = roots.map(name => read("test262/" + name + ".lean"));
  const direct = new Set(texts.flatMap((text, i) => roots[i] === "Prelude" ? [] : importNames(text))
    .filter(name => name !== "Test262Reflexivity" && source(name) !== undefined));
  const checks = [];
  for (const { name } of groups) {
    const text = read("tests/" + name + ".lean");
    if (!importNames(text).some(dep => direct.has(dep))) continue;
    checks.push(name);
    texts.push(text);
  }
  return { modules: screenImports(texts.join("\n"), source), checks };
}

export function screenOutput(rows, output) {
  const statuses = output.split("\n");
  assert.equal(statuses.pop(), "");
  assert.equal(statuses.length, rows.length, "incomplete screen");
  return rows.map(({ path, sha256, modes }, i) => {
    const status = statuses[i];
    assert.ok(allowed.has(status), path);
    return { path, sha256, modes, status };
  });
}

export function probeNames(input) {
  const match = /^probe\/([A-Za-z][A-Za-z0-9]*(?:,[A-Za-z][A-Za-z0-9]*)*)$/.exec(input);
  assert.ok(match && match[0] === input, "expected probe/profile or probe/ReplayBasis");
  const names = match[1].split(",");
  assert.equal(new Set(names).size, names.length, "duplicate family");
  return names;
}

// Compare the ordinary discovery route with a selection of registered
// sources. This intentionally produces no proof receipts or coverage.
export function selection(files, targets, profiles, differences = []) {
  assert.ok(profiles.length, "select at least one registered profile");
  const expected = new Map(), rows = new Map();
  for (const name of profiles) {
    assert.ok(Object.hasOwn(targets,name),"unknown profile " + name);
    // A registered profile may consist solely of observed disagreements.
    // Exercise the discovery driver without moving them into targets.
    const paths = targets[name].length ? targets[name] :
      differences.filter(g => g.profile === name).flatMap(g => g.files);
    assert.ok(paths.length,"empty profile " + name);
    for (const path of paths) {
      assert.ok(files.has(path) && !rows.has(path),path);
      rows.set(path,files.get(path));
      expected.set(path,name);
    }
  }
  return { expected, rows };
}

export function compareSuggestions(expected, hits) {
  const actual = new Map();
  for (const [profile,path] of hits) {
    assert.ok(expected.has(path) && !actual.has(path),path);
    actual.set(path,profile);
  }
  return [...expected].map(([path,profile]) => ({ path, profile, selected:actual.get(path) ?? null }));
}

// Keep the files produced by completed passes inside one private Lean
// directory. A later pass can import them directly. A failed build exits
// before resuming the selector, and no compiled file survives this probe.
export async function selectWithImports(plan, jobs, { lean, compile, driver, source, progress }) {
  const built = new Set(), stages = [];
  let pass = plan.next();
  while (!pass.done) {
    const { name, size } = pass.value;
    const graph = screenImports(driver(name),source);
    const missing = graph.filter(module => !built.has(module));
    const dependencies = imports(missing,source);
    const stage = { name, size, compiled:missing.length, reused:graph.length-missing.length };
    progress?.("imports",stage,0);
    let finished = 0;
    await schedule(missing,jobs,async module => {
      await compile(module);
      if (++finished % 128 === 0 && finished < missing.length)
        progress?.("imports",stage,finished);
    },{ dependencies });
    for (const module of missing) built.add(module);
    stages.push(stage);
    progress?.("select",stage,finished);
    pass = plan.next(lean);
    progress?.("complete",stage,finished);
  }
  return { hits:pass.value, stages };
}

// Count routing and import costs before a cold selector build. The first
// interpreter can decline a compound tag, so these counts exclude retries.
export function selectorCosts(candidates, route, driver, source) {
  const seen = new Set(), groups = new Map();
  for (const line of candidates) {
    const [path, kind] = JSON.parse(line);
    assert.ok(typeof kind === "string" && typeof path === "string" && !seen.has(path),path);
    seen.add(path);
    const name = route(kind);
    if (!groups.has(name)) groups.set(name,{ name, inputs:0, bytes:0, kinds:new Map() });
    const group = groups.get(name);
    group.inputs++;
    group.bytes += Buffer.byteLength(line)+1;
    group.kinds.set(kind,(group.kinds.get(kind) ?? 0)+1);
  }
  const unique = new Set();
  const drivers = Array.from(groups.values(),({name,inputs,bytes,kinds}) => {
    const imports = screenImports(driver(name),source);
    for (const item of imports) unique.add(item);
    return { name, inputs, bytes, modules:imports.length,
      kinds:Object.fromEntries([...kinds].sort((a,b) => b[1]-a[1])) };
  });
  return { inputs:seen.size, modules:unique.size, drivers };
}

async function probeSuggestions(profiles,jobs) {
  const { selectorPasses, suggestionInputs, route } = await import("./check.mjs");
  const corpus = inventory();
  const { expected, rows } = selection(corpus.files,json("targets"),profiles,json("divergences").groups);
  const candidates = suggestionInputs({ ...corpus, files:rows });
  assert.ok(candidates.length,"no selectable inputs");
  const result = await checkScheduled({ modules:[] }, jobs, ({ lean, child, dir }) =>
    selectWithImports(selectorPasses(candidates),jobs,{
      lean, driver:read, source:sourceFor,
      progress(phase,{name,size,compiled,reused},done) {
        console.error("Selector",name,phase,done+"/"+compiled,"modules,",reused,"reused,",size,"inputs");
      },
      async compile(name) {
        const args = ["--root=lean","-o",join(dir,name+".olean"),"lean/"+name+".lean"];
        assert.equal(await child(name,args),"",name);
      },
    }));
  const { hits, stages } = result;
  const selectors = stages.map(stage => stage.name);
  const program = selectors.map(read).join("\n");
  for (const [profile,path] of hits) route(rows.get(path),profile);
  const changed = compareSuggestions(expected,hits).filter(row => row.selected !== row.profile);
  console.error("Discovery matched",rows.size - changed.length,"of",rows.size,"profiles");
  return { schema:"js-lean.selection/1", profiles, tested:rows.size, inputs:candidates.length,
    changed, selectors, stages, revision:pin.revision, selectorSha256:sha256(program), lean:result.lean, jobs };
}

function sourceFor(name) {
  const file = "lean/" + name + ".lean";
  return existsSync(join(project, file)) ? read(file) : undefined;
}

async function screen(input, path, jobs) {
  if (input.startsWith("probe/")) {
    const names = probeNames(input);
    if (names[0] === "Plan") {
      const { selectorFor, suggestionInputs } = await import("./check.mjs");
      const corpus = inventory();
      const files = names.length === 1 ? corpus.files : selection(corpus.files,json("targets"),names.slice(1),json("divergences").groups).rows;
      const candidates = suggestionInputs({ ...corpus, files });
      const result = selectorCosts(candidates,selectorFor,read,sourceFor);
      const plan = { schema:"js-lean.plan/1", revision:pin.revision, sources:files.size, ...result };
      console.log("First-pass selector costs",JSON.stringify(plan.drivers.map(({kinds,...cost}) => cost)));
      writeFileSync(path,JSON.stringify(plan,null,2)+"\n");
      return;
    }
    if (names[0] === "Suggest") {
      const report = await probeSuggestions(names.slice(1),jobs);
      writeFileSync(path,JSON.stringify(report,null,2)+"\n");
      return;
    }
    if (names[0] === "Capabilities") {
      assert.equal(names.length, 1);
      const { capabilities } = await import("./capabilities.mjs");
      const { reentryCapabilities } = await import("./iterator-reentry.mjs");
      const report = capabilities();
      const { dateCapabilities } = await import("./date-reentry.mjs");
      const inv = inventory();
      const {spawnSync} = await import("node:child_process");
      const exercise = async () => {
        const m = await import("node:module"), v = await import("node:vm");
        const source = "import t from './root.js' with { type: 'text' }; export default t;";
        const loads=[];
        const hook = m.registerHooks({
          resolve(s,ctx) {
            loads.push(["resolve",s,ctx.importAttributes]);
            return {shortCircuit:true,url:"test://m/root.js"};
          },
          load(url,ctx) {
            loads.push(["load",url,ctx.importAttributes]);
            return {format:ctx.importAttributes.type ?? "module",shortCircuit:true,source:Buffer.from(source)};
          }
        });
        const r = {};
        try { r.native = (await import("./root.js")).default === source; }
        catch(e) {r.native=[e.name,e.code,e.message]}
        hook.deregister(); r.loads=loads;
        try {
          const blob = new Uint8Array([0xff,1,0]).buffer.transferToImmutable();
          const arr = new Uint8Array(blob);
          r.view = [arr.length,blob.immutable,Array.from(arr),ArrayBuffer.isView(arr)];
          const root = new v.SourceTextModule("import value from './x' with { type: 'bytes' };export default value;");
          const mod = new v.SyntheticModule(["default"],function(){this.setExport("default",arr)});
          await root.link((name,ref,extra)=>{r.attrs=extra.attributes;return mod});
          await root.evaluate();
          r.linked = root.namespace.default === arr;
          r.errors = [];
          for(const test of [()=>blob.resize(0),()=>blob.transfer()])try{test()}catch(e){r.errors.push(e.constructor.name)}
        } catch(e){ r.viewError = [e.name,e.code,e.message] }
        console.log(JSON.stringify(r));
      };
      const ret=spawnSync(process.env.TEST262_TEMPORAL_NODE,
        ["--experimental-vm-modules","--experimental-import-text","--js-immutable-arraybuffer","--input-type=module","-e","("+exercise.toString()+")()"],{
        encoding:"utf8",timeout:8000,env:{...process.env,NODE_OPTIONS:""}});
      report.payload=ret.status===0?JSON.parse(ret.stdout):[ret.status,ret.stderr.slice(0,400)];
      report.reentry = await reentryCapabilities(inv);
      report.dateSetters = dateCapabilities(inv);
      const { tailPath, classifyTemplateTail, templateTailProfile } = await import("./template-tail.mjs");
      report.templateTail = [...inv.files.values()].filter(row => tailPath(row.path)).map(row => ({
        path:row.path, outcome:classifyTemplateTail({row,source:inv.read(row),profile:templateTailProfile},inv.harness),
      }));
      assert.equal(report.templateTail.length,2);
      const { callTailPath, classifyCallTail, callTailProfileFor } = await import("./call-tail.mjs");
      report.callTail = [...inv.files.values()].filter(row => callTailPath(row.path)).map(row => ({
        path:row.path, outcome:classifyCallTail({row,source:inv.read(row),profile:callTailProfileFor(row.path)},inv.harness),
      }));
      assert.equal(report.callTail.length,6);
      console.log(JSON.stringify(report));
      writeFileSync(path, JSON.stringify(report, null, 2) + "\n");
      return;
    }
    if (names.includes("propertyEscapes") || names.includes("ReplayEscapes")) {
      const { checkCatalogue } = await import("./property-cross-check.mjs");
      checkCatalogue();
    }
    const { prepare, probe, engineReview, scriptReview } = await import("./check.mjs");
    const work = prepare(inventory(), json("targets"), json("divergences"));
    const { checkDifferenceLinks } = await import("./publish.mjs");
    checkDifferenceLinks(work);
    const closure = (roots, groups) => screenBuilds(roots, groups, read, sourceFor);
    const report = names.length === 2 && names[0] === "Engines" && names[1] === "Scripts" ? await scriptReview(work)
      : names[0] === "Engines" ? engineReview(work,names.slice(1))
      : names[0] === "Isolate" ? await probe(work,names.slice(1),closure,jobs,true)
      : await probe(work, names, closure, jobs);
    console.log(JSON.stringify(report));
    writeFileSync(path, JSON.stringify({ ...report, revision: pin.revision }, null, 2) + "\n");
    return;
  }
  const name = screenName(input);
  const config = json("screen/" + name);
  const selector = read("test262/screen/" + name + ".lean");
  const source = selector + "\n" + read("test262/screen/Driver.lean");
  const modules = screenImports(source, sourceFor);
  assert.ok(modules.length);
  const corpus = inventory();
  const divergences = json("divergences");
  const excluded = new Set([
    ...Object.values(json("targets")).flat(), ...json("diagnostics").map(r => r.path),
    ...divergences.groups.flatMap(g => g.files), ...divergences.noDiagnostic,
  ]);
  const rows = screenRows(corpus.files, config, excluded);
  console.error("Screen", name, "on", rows.length, "unregistered sources using", modules.length, "modules.");
  const result = await checkScheduled({ modules }, jobs, ({ lean, dir }) => {
    const script = join(dir, "Screen.lean");
    writeFileSync(script, source);
    const findings = [];
    for (let i = 0; i < rows.length; i += 256) {
      const group = rows.slice(i, i + 256);
      const input = group.map(row => JSON.stringify(corpus.read(row))).join("\n") + "\n";
      findings.push(...screenOutput(group, lean("screen-" + i, ["--run", script], input)));
    }
    return { findings };
  });
  const counts = Object.fromEntries(Array.from(allowed, tag =>
    [tag, result.findings.filter(r => r.status === tag).length]));
  console.log(JSON.stringify(counts));
  writeFileSync(path, JSON.stringify({
    schema: "js-lean.candidates/1", revision: pin.revision, name, node: result.node, lean: result.lean,
    jobs, threads: result.threads, selectorSha256: sha256(source), counts, candidates: result.findings,
  }, null, 2) + "\n");
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await screen(process.argv[2], process.argv[3], slots(process.env.TEST262_JOBS));
}
