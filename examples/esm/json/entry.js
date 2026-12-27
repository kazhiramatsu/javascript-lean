import "./warm.js";
import "./cache.mjs";
import "./warm.js";
import catalog from "./catalog.json" with { type: "json" };
import * as view from "./catalog.json" with { type: "json" };

assert.sameValue(catalog, globalThis.warmedCatalog);
assert.sameValue(catalog, globalThis.cachedCatalog);
assert.sameValue(view.default, catalog);
assert.sameValue(Object.getOwnPropertyNames(view).length, 1);
assert.sameValue(catalog.__proto__, 42);
assert.sameValue(Object.getPrototypeOf(catalog), Object.prototype);
assert(Array.isArray(catalog.items));
assert.sameValue(catalog.items[0], "tea");
assert.sameValue(catalog.items[1], -0);
assert.sameValue(catalog.price, 10.5);

catalog.price = 12;
assert.sameValue(view.default.price, 12);
assert.sameValue(globalThis.cachedCatalog.price, 12);
