// The object argument's conversion marker stays false even if the
// method is absent. Check the close flag and the precise throw class.
const specs = new Map([
  ["skipped-elements-not-a-number", ["TypeError", 7, "boolean: iterator closed"]],
  ["skipped-elements-no-coercion", ["TypeError", 2,
    "iterator closed when skippedElements validation fails"]],
  ["skipped-elements-too-large-rangeerror", ["RangeError", 2, "Number.MAX_SAFE_INTEGER + 1: throws RangeError"]],
]);

export function skippedExpectation(method, check, present) {
  if (method !== "includes" || !specs.has(check)) return;
  const [expected, count, label] = specs.get(check);
  if (present) {
    return { caught: Array.from({ length: count }, () => [expected, expected]), outcome: "normal" };
  }
  const mismatch = expected === "RangeError" ? "Expected a RangeError but got a TypeError"
    : "Expected SameValue(«false», «true») to be true";
  return {
    caught: [[expected, "TypeError"]],
    outcome: "Test262Error",
    message: label + " " + mismatch,
  };
}
