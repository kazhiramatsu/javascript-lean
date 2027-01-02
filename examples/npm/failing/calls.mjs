function divide(x) {
  return 42n / x;
}

export function total(x) {
  return divide(1n) + divide(x);
}
