function id(x) { return x; }
function fixed() { return 2n; }
function pick(a, b) { return a; }
export function choose(x) {
  const n = -x;
  return n === 0n ? fixed() : pick(id(x), n);
}
export function orElse(x) { return x || fixed(); }
export function arithmetic(x) { return pick(x, (x - 4n) * 3n + 2n); }
export function lastThrows(x) { return pick(id(x), 1n / x); }
export function firstThrows(x) { return pick(1n / x, id(x)); }
export function both(x) { return pick(id(x), id(x + 1n)); }
