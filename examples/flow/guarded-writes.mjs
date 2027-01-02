export function safe(x) {
  x ||= 1n;
  return divide(x);
}

export function skipped(x) {
  const y = 0n;
  y &&= divide(0n);
  y ??= divide(0n);
  return x;
}

function divide(d) {
  return 12n / d;
}
