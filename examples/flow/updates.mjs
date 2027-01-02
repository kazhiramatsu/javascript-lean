export function edit(x) {
  let y = x;
  y += 3n;
  y++;
  --y;
  return y;
}

export function rejected(x) {
  const y = x;
  y /= 0n;
  return y;
}

export function locked(x) {
  const y = x;
  ++y;
  return y;
}

export function discarded(x) {
  12n / x;
  return 5n;
}
