function maybeLength(s) {
  return s?.length;
}

export function strictLength(s) {
  return s.length;
}

export function second(s) {
  return s[1];
}

export function exactZero(n) {
  return Object.is(n, -0);
}

export function fallbackBig(n) {
  return n ?? -1n;
}

export function short(x) {
  return x || x[7];
}
