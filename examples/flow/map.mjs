function quotient(x) {
  return 120n / x;
}

export function ratios(xs) {
  return xs.map(quotient);
}
