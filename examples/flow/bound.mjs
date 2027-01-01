function quotient(x) {
  return 120n / x;
}

export function defer(x) {
  return quotient.bind(null, x);
}

export function viaBound(x) {
  return defer(x)();
}
