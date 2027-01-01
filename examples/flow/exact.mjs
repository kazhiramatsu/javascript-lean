export function exact(x) {
  if (Number.isSafeInteger(x)) return BigInt(x);
  return null;
}
