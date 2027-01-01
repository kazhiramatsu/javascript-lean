export function throughBound(x) {
  const seen = {};
  class Probe {
    static [Symbol.hasInstance](value) {
      seen.subject = value;
      seen.target = this;
      return true;
    }
  }
  const check = Probe.bind(null);
  return x instanceof check;
}
