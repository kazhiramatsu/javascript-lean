export function local(x) {
  let y = x;
  y = twice(y);
  if (x < 0n) y = -y;
  return y;
}

export function rejected(x) {
  const y = 0n;
  y = 12n / x;
  return y;
}

export function inner(x) {
  const y = x;
  if (x) {
    let y = 1n;
    y = y + x;
    return y;
  }
  return y;
}

function twice(x) {
  x = x * 2n;
  return x;
}
