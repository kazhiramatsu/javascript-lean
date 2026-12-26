// The only JS oracle. No imports of the module under verification.
// Trace entry after evaluating all arguments, before entering the callee.
const seed = Number(process.argv[2]);
let state = seed >>> 0;
const word = () => BigInt(state = (Math.imul(state, 1664525) + 1013904223) >>> 0);
const inputs = [-9007199254740993n, -43n, -7n, -5n, -1n, 0n, 1n, 5n, 7n, 43n, 9007199254740993n];
for (let i = 0; i < 5; i++) {
  inputs.push(BigInt.asIntN(128, word() << 96n | word() << 64n | word() << 32n | word()));
}

const modules = {
  "guarded.mjs": {
    quotient: x => 42n / x,
    guarded: x => x && call("quotient", x),
    eager: x => 42n / x,
  },
  "operations.mjs": {
    id: x => x,
    fixed: () => 2n,
    pick: (a, b) => a,
    choose: x => {
      const n = -x;
      return n === 0n ? call("fixed") : call("pick", call("id", x), n);
    },
    orElse: x => x || call("fixed"),
    arithmetic: x => call("pick", x, (x - 4n) * 3n + 2n),
    lastThrows: x => call("pick", call("id", x), 1n / x),
    firstThrows: x => call("pick", 1n / x, call("id", x)),
    both: x => call("pick", call("id", x), call("id", x + 1n)),
  },
};
let functions, calls;
function call(name, ...args) {
  calls.push({ name, args });
  return functions[name](...args);
}

const rows = [];
for (const [module, program] of Object.entries(modules)) {
  functions = program;
  for (const [name, fn] of Object.entries(program)) {
    for (const x of fn.length ? inputs : [0n]) {
      const args = [x, x + 1n].slice(0, fn.length);
      calls = [];
      let completion;
      try {
        completion = { return: fn(...args) };
      } catch (error) {
        if (!(error instanceof RangeError)) throw error;
        completion = { throw: "RangeError" };
      }
      rows.push({ module, name, args, completion, calls });
    }
  }
}
console.log(JSON.stringify({ node: process.version, seed, rows }, (_, v) =>
  typeof v === "bigint" ? v + "n" : v));
