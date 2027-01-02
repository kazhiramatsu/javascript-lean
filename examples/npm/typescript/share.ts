const divide = (x: bigint): bigint => 42n / x;

export const share = (x: bigint): bigint => x && divide(x);
