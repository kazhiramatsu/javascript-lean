export function receiver() {
  return this;
}

export function reject(value) {
  throw value;
}

export function install(box, value) {
  Object.defineProperty(box, "x", { get: receiver, set: reject });
  return box.x.x = value;
}
