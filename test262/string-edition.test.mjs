import assert from "node:assert/strict";
import test from "node:test";
import { stringDiagnostic, validateStringEdition, validateUnrelated } from "./string-edition.mjs";

test("primitive protocol edition changes are restricted to the installed symbol", () => {
  const root = "test/built-ins/String/prototype/";
  const path = root + "matchAll/cstm-matchall-on-string-primitive.js";
  const profile = "stringEditionArray";
  const row = { path, flags: [], phase: "positive", type: null, features: ["Symbol.matchAll"],
    includes: ["compareArray.js"], harness: ["assert.js","sta.js","compareArray.js"], modes: ["sloppy","strict"] };
  assert.equal(validateStringEdition(row,profile).assertions,7);
  assert.throws(() => validateStringEdition(row,"stringEdition"));
  const unrelated = root + "matchAll/cstm-matchall-on-boolean-primitive.js";
  assert.equal(stringDiagnostic(unrelated),undefined);
  validateUnrelated({ ...row, path:unrelated });
  assert.throws(() => validateUnrelated(row));
  assert.throws(() => validateUnrelated({ ...row, path:unrelated, features:["Symbol.match"] }));
  for (const patch of [{ path: unrelated },{ includes: [] },{ flags: ["generated"] },
    { features: ["Symbol.match"] },{ modes: ["sloppy"] },{ harness: ["assert.js","sta.js"] }]) {
    assert.throws(() => validateStringEdition({ ...row,...patch },profile));
  }
});
