// Used with the common, pristine runner followed by an independent
// traceIteratorProposalAssertions pass in a second disposable realm.
export const stepChecks=new Set([
  "get-next-method-throws",
  "next-method-returns-non-object",
  "next-method-throws",
  "next-method-returns-throwing-done",
  "next-method-returns-throwing-value",
  "next-method-returns-throwing-value-done",
]);

export function stepExpectation(method,check,present) {
  if (!["includes","chunks","windows"].includes(method)||!stepChecks.has(check)) return;
  const done=check==="next-method-returns-throwing-value-done";
  const expected=check==="next-method-returns-non-object"?"TypeError":"Test262Error";
  if (present) return {caught:done?[]:[[expected,expected]],outcome:"normal"};
  // The eager call and the throwing next getter cases are inside the
  // thunk. The other groups try to allocate a helper before assert.
  if (done || (method!=="includes" && check!=="get-next-method-throws")) {
    return {caught:[],outcome:"TypeError"};
  }
  if (expected==="TypeError") return {caught:[["TypeError","TypeError"]],outcome:"normal"};
  return {
    caught:[["Test262Error","TypeError"]],
    outcome:"Test262Error",
    message:"Expected a Test262Error but got a TypeError",
  };
}
