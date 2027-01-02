export function unwind(n) {
  if (n === 0n) { return 0n; }
  return 1n + unwind(n - 1n);
}
