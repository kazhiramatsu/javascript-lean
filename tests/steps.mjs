export function identity(x) { return x; }
export function fallback(x) { return x ?? 7n; }
export function truthFallback(x) { return x || false; }
export function guard(x) { return x && !x; }
export function branch(x) { return x.length ? x[0] : !x; }
export function optionalHead(x) { return x?.[0] ?? false; }
export function eighth(x) { return x.length > 7 ? x[7] : x; }
export function signed(x) { return Object.is(x, -0) ? !x : x; }
export function nested(x) { return (x && x[0]) || true; }
export function choice(x) { return Number.isNaN(x) ? null : (x ?? false); }
export function gated(x) { return x && (x[0] ?? false); }
export function optionalLength(x) { return x?.length; }
