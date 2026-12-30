import assert from "node:assert/strict";
import { catalogEntryNumbers, catalogEntryMetadata, preflightIntlCatalogEntry, traceIntlCatalogEntry } from "./intl-catalog-entry.mjs";
import { catalogShapeNumbers, catalogShapeMetadata, preflightIntlCatalogShape, traceIntlCatalogShape } from "./intl-catalog-shape.mjs";

// Table 30 includes tols. The base runtime has only 77 of the 78 keys.
// Keep the exact same preconditions, observers and source on the newer runtime.
export const catalogNumbers = path => catalogEntryNumbers(path) || catalogShapeNumbers(path);

export function numberCatalogMetadata(row,profile) {
  assert.ok(catalogNumbers(row.path),row.path);
  (catalogEntryNumbers(row.path) ? catalogEntryMetadata : catalogShapeMetadata)(row,profile);
}

export function observeNumberCatalog({path},script,ctx,fresh) {
  const entry = catalogEntryNumbers(path);
  assert.ok(entry || catalogShapeNumbers(path),path);
  const expected = (entry ? preflightIntlCatalogEntry : preflightIntlCatalogShape)(ctx,path);
  script.runInContext(ctx,{timeout:2900});
  const replay = (entry ? traceIntlCatalogEntry : traceIntlCatalogShape)(fresh(),script,path);
  assert.equal(replay.advertised,expected,path);
}
