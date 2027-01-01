export function even(n) {
  if (n === 0n) { return true; }
  return odd(n - 1n);
}

export function odd(n) {
  if (n === 0n) { return false; }
  return even(n - 1n);
}
