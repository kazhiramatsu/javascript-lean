function quotient(x) {
  return 120n / x;
}

function apply(fn, x) {
  return fn(x);
}

export function unguarded(x) {
  return apply(quotient, x);
}
