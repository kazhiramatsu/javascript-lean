export function count(x) {
  let total = 0n;
  while (x > 0n) {
    total = total + 1n;
    x = x - 1n;
  }
  return total;
}
