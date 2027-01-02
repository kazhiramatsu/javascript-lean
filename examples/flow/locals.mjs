export function affine(x) {
  const y = twice(x);
  let z = y + 3n;
  return twice(z);
}

export function fail(x) {
  const unused = 12n / x;
  return +x;
}

function twice(x) {
  return 2n * x;
}
