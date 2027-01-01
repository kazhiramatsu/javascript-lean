export function roundedKey(x) {
  const table = {
    9_007_199_254_740_993: x,
    9_007_199_254_740_993n: -1e-400,
    0b10: +".5"
  };
  return table[0x20_0000_0000_0000n];
}
