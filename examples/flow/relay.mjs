export function relay(x) {
  const target = {};
  const handler = {
    set(t, k, v, r) {
      t.writer = r;
      return Reflect.set(t, k, v, r);
    },
    get(t, k, r) {
      t.reader = r;
      return Reflect.get(t, k, r);
    }
  };
  const handle = Proxy.revocable(target, handler);
  handle.proxy.item = x;
  const answer = handle.proxy.item;
  handle.revoke();
  return answer;
}
