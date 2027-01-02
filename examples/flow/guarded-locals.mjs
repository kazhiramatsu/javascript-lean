export function safe(x) {
  if (x === 0n) { return 0n; }
  const q = divide(x);
  return q;
}

export function absolute(x) {
  const y = x < 0n ? -x : x;
  return y;
}

export function early(x) {
  return (+x, divide(0n));
}

function divide(d) {
  return 12n / d;
}
