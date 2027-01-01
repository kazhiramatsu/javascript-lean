function Box(value) {
  if (new.target) this.value = value;
  else return value;
}

export function unpack(value) {
  return new Box(value).value;
}
