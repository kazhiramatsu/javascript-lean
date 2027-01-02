export function safe(x) { return x && divide(x); }
export function early(x) { return first(+x, divide(0n)); }
function first(a, b) { return a; }
function divide(d) { return 12n / d; }
