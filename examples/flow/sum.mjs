export function makeSum() {
  const sum = n => n === 0n ? 0n : n + sum(n - 1n);
  return sum;
}

export function sumTo(n) {
  const f = makeSum();
  return f(n);
}
