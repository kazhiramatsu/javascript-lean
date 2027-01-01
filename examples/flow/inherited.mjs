export function inherited(value) {
  class Base {
    copy() {
      return this.item;
    }
  }

  class Holder extends Base {
    item = value;

    constructor() {
      super();
    }

    copy() {
      return super.copy();
    }
  }

  return new Holder().copy();
}
