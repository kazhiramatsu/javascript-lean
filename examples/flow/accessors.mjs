export function raise() {
  throw this;
}

export function ignore(value) {
  return false;
}

export function get(box) {
  return box.x;
}

export function set(box, value) {
  return box.x = value;
}
