export function owner() {
  return this;
}

export function attached(obj) {
  return (obj.f)();
}

export function detached(obj) {
  return (0, obj.f)();
}
