export function keyedInput(x) {
  const record = { order: "" };
  const name = {
    [Symbol.toPrimitive](hint) {
      record.order += hint;
      return Symbol.toStringTag;
    }
  };
  record[name] = (record.order = "rhs-") && x;
  return record;
}
