export function difference(x) {
  return x === 2n ? 5n : x - difference(x - 3n);
}
