// The dependency reads this var while the entry is still evaluating.
import { initial, total as visible, update } from "./public.mjs";
import * as ledger from "./public.mjs";
export var starting = 11;

assert.sameValue(initial, undefined);
assert.sameValue(starting, 11);
assert.sameValue(visible, 1);
assert.sameValue(update(), 1);
assert.sameValue(visible, 2);
assert.sameValue(ledger.total, 2);
assert.throws(TypeError, function () { visible = 3; });
assert.sameValue(ledger.total, 2);
