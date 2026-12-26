export function product(n) {
  return n === 1n ? 1n : n * product(n - 2n);
}
