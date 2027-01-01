export function divide(x) { return 12n / x; }
function identity(x) { return ~~x; }
export function together(x, y) { return (x + y) << 1n; }
export function maybe(n, d) { return d && n / d; }
export function impossible(x) { return +x || 1n; }
