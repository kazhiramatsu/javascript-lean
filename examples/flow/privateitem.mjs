export function privateItem(value) {
  class Box {
    #item;
    get #payload() { return this.#item; }
    set #payload(x) { this.#item = x; }
    #read() { return this.#payload; }
    run(x) {
      this.#payload = x;
      return #item in this ? this.#read() : undefined;
    }
  }
  return new Box().run(value);
}
