// Each name is an additional theorem about the same source as the
// primary verdict. The caller must still check the complete source echo.
import assert from "node:assert/strict";

const native = new Set([
  "asyncChainAwait", "asyncChainReturn", "asyncOptionalAwait", "asyncHead", "asyncNull",
  "asyncGeneratorQueue", "asyncGeneratorBrand", "asyncGeneratorRequests", "asyncGeneratorAwaitRequests",
  "asyncGeneratorConstruct", "asyncGeneratorReentry", "generatorSyncPromise", "asyncYieldMethod",
  "asyncYieldTicks", "asyncSpread", "asyncSpreadCompare", "asyncYieldFlow", "asyncYieldFlowConstructor",
  "asyncYieldIdentifierSloppy",
]);
const separateRules = new Set(["asyncChainAwait", "asyncChainReturn", "asyncOptionalAwait", "asyncYieldFlow", "asyncYieldFlowConstructor", "asyncYieldIdentifierSloppy", "asyncYieldTicks", "asyncGeneratorConstruct", "asyncGeneratorReentry", "generatorSyncPromise", "asyncGeneratorRequests", "asyncGeneratorAwaitRequests", "asyncGeneratorBrand", "asyncGeneratorQueue", "asyncSpread", "asyncSpreadCompare", "asyncHead", "asyncNull"]);

export function queueTheorems(profile, diagnostic) {
  if (profile === "asyncChainRejected") {
    assert.equal(diagnostic, true, "rejection is diagnostic only");
    return ["reactions"];
  }
  if (!native.has(profile)) return [];
  assert.equal(diagnostic, false, profile);
  return separateRules.has(profile) ? ["queue", "reactions"] : ["queue"];
}

export function queueCoverage(proofs, diagnostics) {
  const count = () => ({ files: 0, variants: 0 });
  const result = { native: count(), reactions: count(), diagnostics: count() };
  for (const [rows, diagnostic] of [[proofs,false],[diagnostics,true]]) {
    for (const { profile, modes, path, audit } of rows) {
      const extra = queueTheorems(profile,diagnostic);
      if (!extra.length) continue;
      const names = Object.keys(audit);
      const id = names[0]?.split(".")[0];
      assert.match(id,/^Case[0-9]+$/,path);
      const primary = diagnostic ? "diagnostic" : "proved";
      assert.deepEqual(names,[primary,...extra].map(k => id + "." + k),path);
      for (const key of names)
        assert.deepEqual(audit[key],audit[key].length ? ["propext"] : [],key);
      for (const key of extra) {
        const group = diagnostic ? result.diagnostics : key === "queue" ? result.native : result.reactions;
        group.files++;
        group.variants += modes.length;
      }
    }
  }
  return result;
}
