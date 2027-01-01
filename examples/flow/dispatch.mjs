export function dispatch(x) {
  const Product = function (item) {
    this.item = item;
    this.builder = new.target;
  };
  const handler = {
    apply(target, receiver, args) {
      this.callArgs = args;
      return new factory(args[0]);
    },
    construct(target, args, newTarget) {
      this.newArgs = args;
      return Reflect.construct(target, args, newTarget);
    }
  };
  const factory = new Proxy(Product, handler);
  return factory(x);
}
