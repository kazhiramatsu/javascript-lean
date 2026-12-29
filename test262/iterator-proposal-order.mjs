// Feed this into the existing traceIteratorProposalAssertions observer.
// The missing includes path gets through two TypeError checks, but
// never calls return. The first array comparison then fails.
export function orderExpectation(method, check, present) {
  if (check !== "argument-effect-order" || !["chunks", "windows", "includes"].includes(method)) return;
  const type = ["TypeError", "TypeError"];
  const range = ["RangeError", "RangeError"];
  if (present) {
    const caught = method === "includes" ? [type, type, range]
      : method === "windows" ? [type, range, type] : [type, range];
    return { caught, outcome: "normal" };
  }
  if (method === "includes") {
    return {
      caught: [type, type],
      outcome: "Test262Error",
      // assert.compareArray appends a space and then the empty message.
      message: "Actual [] and expected [return] should have the same contents. ",
    };
  }
  return {
    caught: [type, ["RangeError", "TypeError"]],
    outcome: "Test262Error",
    message: "Expected a RangeError but got a TypeError",
  };
}
