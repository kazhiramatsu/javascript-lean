export function read() {
  return this.n++;
}

export function write(v) {
  return this.n += v;
}

export function bump(box) {
  return box.x++;
}
