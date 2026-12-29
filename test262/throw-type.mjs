import assert from "node:assert/strict";
import { Script } from "node:vm";

// These exact messages are scoped to the pinned engine and test revision.
// Both the input path and the last reached comparison matter.
export const throwTypeDiagnostics = new Map([
  ["test/built-ins/Function/prototype/arguments/prop-desc.js",
    "Function.prototype.arguments property getter/setter are the same function Expected SameValue(«function get arguments() { [native code] }», «function set arguments() { [native code] }») to be true"],
  ["test/built-ins/Function/prototype/caller-arguments/accessor-properties.js",
    "Function.prototype.arguments and Function.prototype.caller accessor functions should match (%ThrowTypeError%) Expected SameValue(«function get caller() { [native code] }», «function get arguments() { [native code] }») to be true"],
  ["test/built-ins/Function/prototype/caller/prop-desc.js",
    "Caller property getter/setter are the same function Expected SameValue(«function get caller() { [native code] }», «function set caller() { [native code] }») to be true"],
  ["test/built-ins/ThrowTypeError/unique-per-realm-function-proto.js",
    "arguments.get Expected SameValue(«function () { [native code] }», «function get arguments() { [native code] }») to be true"],
]);

export function throwTypeProfile(path) {
  assert.ok(throwTypeDiagnostics.has(path), path);
  return path.endsWith("/prop-desc.js") ? "throwTypeHelper" : "throwType";
}

// Obtain all five identities without calling or replacing any accessor.
// They are from the same realm that will run the actual Script.
const split = new Script(`(() => {
  const own = Object.getOwnPropertyDescriptor;
  const caller = own(Function.prototype, "caller");
  const args = own(Function.prototype, "arguments");
  const callee = own((function () { "use strict"; return arguments; })(), "callee");
  const functions = [caller.get, caller.set, args.get, args.set, callee.get];
  return functions.every(f => typeof f === "function") &&
    new Set(functions).size === 5 && callee.get === callee.set &&
    caller.configurable && args.configurable && !callee.configurable &&
    !caller.enumerable && !args.enumerable && !callee.enumerable;
})()`);

export function checkSplit(ctx, path) {
  assert.equal(split.runInContext(ctx, { timeout: 1000 }), true, path);
}
