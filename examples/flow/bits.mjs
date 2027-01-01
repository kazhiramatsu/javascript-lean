export function twice(x) {
  return ~~x;
}

export function half(x) {
  return x >>= 1n;
}

export function unsigned(x) {
  return x >>> 0n;
}
