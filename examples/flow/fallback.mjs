export function limit(x) {
  return x ?? Number.MAX_SAFE_INTEGER;
}

export function fallback(x) {
  return x ?? Infinity;
}

export function substitute(x, undefined) {
  return x ?? undefined;
}
