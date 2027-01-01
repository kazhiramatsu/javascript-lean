export function captureThis() {
  return () => this;
}

export function makeFunction() {
  return function pick() { return this; };
}

export function makeObject() {
  return { pick() { return this; } };
}
