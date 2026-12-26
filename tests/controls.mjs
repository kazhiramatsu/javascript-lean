export function fallback(x) { return x ?? 'fallback'; }
export function disjoin(x) { return x || 'fallback'; }
export function conjoin(x) { return x && !x; }
export function logical(x) { return !(x || (x ?? true)); }
export function truthy(x) { return !!x; }
export function onlyNull(x) { return x === null; }
export function onlyUndefined(x) { return x === undefined; }
export function either(x) { return x == null; }
export function signed(x) { return Object.is(x, -0) ? '-0' : x === 0 ? '+0' : x; }
export function positiveZero(x) { return Object.is(x, 0); }
export function finite(x) { return Number.isFinite(x) && x; }
export function nan(x) { return Number.isNaN(x) ? -0 : x; }
export function midPoint(x) { return x ? 9007199254740993 : -9007199254740995; }
export function big(x) { return x && 9007199254740993n; }
export function edge(x) { return x ?? -Infinity; }
export function size(x) { return x.length; }
export function optionalSize(x) { return x?.length ?? 0; }
export function first(x) { return x[0]; }
export function optionalFirst(x) { return x?.[0]; }
export function second(x) { return x.length > 1 ? x[1] : undefined; }
export function eighth(x) { return x.length > 7 && x[7]; }
export function firstOrMissing(x) { return x != null && x.length > 0 ? x[0] : 'missing'; }
export function skip(x) { return x ?? x[0]; }
export function abrupt(x) { return !(x[0] ? x : ''); }
export function echo(x) { return x ? '😀' : '\uD83D'; }
