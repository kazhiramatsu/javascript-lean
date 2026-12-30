import assert from "node:assert/strict";
import { numeralDifference, observeNumeralDifference } from "./intl-numeral-difference.mjs";
import { numeralMetadata, preflightIntlNumeral, traceIntlNumeral } from "./intl-numeral.mjs";
import { catalogEntryNumbers, catalogEntryMetadata, preflightIntlCatalogEntry, traceIntlCatalogEntry } from "./intl-catalog-entry.mjs";
import { catalogShapeNumbers, catalogShapeMetadata, preflightIntlCatalogShape, traceIntlCatalogShape } from "./intl-catalog-shape.mjs";

// Table 30 includes tols. The base runtime has only 77 of the 78 keys.
// Keep the exact same preconditions, observers and source on the newer runtime.
export const catalogNumbers = path => catalogEntryNumbers(path) || catalogShapeNumbers(path) || numeralDifference(path);

// A separate v25 trace guards the documented version difference. These
// observations have no independent effect on credited files or modes.
export function checkPreviousResolution(cases,harness) {
  for (const {row,source} of cases) {
    if (!numeralDifference(row.path)) continue;
    assert.equal(process.version,"v25.2.1");
    for (const mode of row.modes)
      assert.equal(observeNumeralDifference(row,source,harness,mode),1,row.path);
  }
}

export function numberCatalogMetadata(row,profile) {
  if (numeralDifference(row.path)) return numeralMetadata(row,profile);
  assert.ok(catalogNumbers(row.path),row.path);
  (catalogEntryNumbers(row.path) ? catalogEntryMetadata : catalogShapeMetadata)(row,profile);
}

export function observeNumberCatalog({path},script,ctx,fresh) {
  if (numeralDifference(path)) {
    const expected = preflightIntlNumeral(ctx,path);
    script.runInContext(ctx,{timeout:1800});
    assert.equal(traceIntlNumeral(fresh(),script,path),expected,path);
    return;
  }
  const entry = catalogEntryNumbers(path);
  assert.ok(entry || catalogShapeNumbers(path),path);
  const expected = (entry ? preflightIntlCatalogEntry : preflightIntlCatalogShape)(ctx,path);
  script.runInContext(ctx,{timeout:2900});
  const replay = (entry ? traceIntlCatalogEntry : traceIntlCatalogShape)(fresh(),script,path);
  assert.equal(replay.advertised,expected,path);
}
