export function quotient(x) { return twice(divide(x)) + 1n; }
export function guard(x) { return x && quotient(x); }
export function unused(x) { return first(x, divide(0n)); }
export function order(x) { return first(+x, divide(0n)); }
function first(x) { return x; }
function twice(x) { return x << 1n; }
function divide(d) { return 12n / d; }
