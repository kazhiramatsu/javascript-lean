export var original = import.meta;
export function owner() { return import.meta; }
import.meta.label = "owner";
assert.sameValue(import.meta.label, "owner");
