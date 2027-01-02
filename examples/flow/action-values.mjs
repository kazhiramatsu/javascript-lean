export function steps(x) {
  return x++ + ++x;
}

export function compound(x) {
  return (x += (x = 5n)) + x;
}

export function order(x) {
  return subtract(x++, ++x);
}

export function saved(x) {
  const prior = x++;
  {
    const prior = ++x;
    x += prior;
  }
  return x - prior;
}

export function branch(x) {
  if (x++ < 0n) return x;
  return --x;
}

export function locked(x) {
  const y = 0n;
  return y = 5n / x;
}

function subtract(a, b) {
  return a - b;
}
