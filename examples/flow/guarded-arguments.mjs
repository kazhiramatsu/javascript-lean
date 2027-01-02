export function normalized(x) {
  return divide(x ||= 1n);
}

export function skipped(x) {
  const y = 0n;
  return (y &&= divide(0n)) || divide(x ||= 1n);
}

export function stopped(x) {
  return first(5n / (x = 0n), divide(x));
}

function first(a, b) {
  return a;
}

function divide(d) {
  return 12n / d;
}
