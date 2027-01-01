function quotient(x) {
  return 120n / x;
}

function apply(fn, x) {
  return fn(x);
}

export function safe(x) {
  if (x === 0n) { return 0n; }
  return apply(quotient, x);
}
