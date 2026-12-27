import { original, owner } from "./owner.js";

assert.sameValue(owner(), original);
assert.notSameValue(owner(), import.meta);
assert.sameValue(Object.getPrototypeOf(import.meta), null);
assert.sameValue(import.meta.label, undefined);
import.meta.label = "entry";
assert.throws(SyntaxError, function () { eval("import.meta"); });
assert.throws(SyntaxError, function () { (0, eval)("export default 1;"); });
assert.sameValue(import.meta.label, "entry");
assert.sameValue(delete import.meta.label, true);
assert.sameValue(import.meta.label, undefined);
