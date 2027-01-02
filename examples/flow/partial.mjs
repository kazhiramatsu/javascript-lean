function quotient(x) {
  return 120n / x;
}

export function retry(x) {
  if (x === 0n) { return retry(x); }
  return quotient(x);
}

export function wait(x) {
  if (x === 0n) { while (true) {} }
  return retry(x);
}
