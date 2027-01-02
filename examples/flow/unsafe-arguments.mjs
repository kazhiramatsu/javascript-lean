export function normalized(x) {
  return divide(x &&= 1n);
}

function divide(d) {
  return 12n / d;
}
