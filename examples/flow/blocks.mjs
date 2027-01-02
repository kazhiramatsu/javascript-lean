export function nested(x) {
  let y = x;
  {
    let z = 2n;
    y += z;
    {
      let y = z;
      y += 3n;
      z = y;
    }
    y += z;
  }
  return y;
}

export function early(x) {
  let y = 1n;
  if (x) {
    y += x;
    if (x < 0n) return y;
    y *= 2n;
  }
  return y;
}

export function fail(x) {
  let y = x;
  {
    const y = x;
    y += 1n;
  }
  return y;
}

export function signed(x) {
  if (x < 0n) {
    x = -x;
  } else {
    x++;
  }
  return x;
}
