function quotient(x) {
  return 120n / x;
}

export function viaCall(x) {
  return quotient.call(null, x);
}

export function viaApply(xs) {
  return quotient.apply(null, xs);
}

export function viaReflect(xs) {
  return Reflect.apply(quotient, null, xs);
}
