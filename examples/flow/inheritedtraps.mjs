export function inheritedTraps(x) {
  const state = {};
  class Parent {}
  const handler = {
    get(target, key, receiver) {
      if (key === "prototype") return Reflect.get(target, key, receiver);
      state.reader = receiver;
      return state[key];
    },
    set(target, key, value, receiver) {
      state.writer = receiver;
      state[key] = value;
      return true;
    }
  };
  const wrapped = new Proxy(Parent, handler);
  class Child extends wrapped {}
  Child.item = x;
  return Child.item;
}
