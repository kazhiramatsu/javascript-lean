export function stride(x) {
  return x === 2n ? 5n : x + stride(x - 3n);
}
