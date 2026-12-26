function fallback(x) {
  return x ?? "missing";
}

export function truthFallback(x) {
  return x || "missing";
}

export function firstUnit(s) {
  return s.length > 0 ? s[0] : undefined;
}

export function signed(x) {
  return x === 0 ? 0 : x;
}

export function keepZero(x) {
  return Object.is(x, -0) ? -0 : x;
}

export function emoji(x) {
  return x ? '😀' : '\uD83D';
}

export function rounded(x) {
  return x ? 9007199254740993 : -0;
}
