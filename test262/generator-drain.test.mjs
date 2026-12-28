// Small independent regressions for Test262AsyncGeneratorDrainExamples.
// None of these programs contribute to the Test262 coverage totals.
import assert from "node:assert/strict";
import test from "node:test";

async function* empty() {}

async function completed() {
  const it = empty();
  assert.deepEqual(await it.next(), { value: undefined, done: true });
  return it;
}

function gate() {
  let release, fail;
  const promise = new Promise((resolve, reject) => { release = resolve; fail = reject; });
  return { promise, release, fail };
}

function watch(log, label, promise) {
  assert.equal(Object.getPrototypeOf(promise), Promise.prototype);
  return promise.then(
    result => { log.push([label, result]); },
    error => { log.push([label, "throw", error]); },
  );
}

const done = value => ({ value, done: true });

for (const reject of [false,true]) {
  test("a pending return blocks both next and throw through " + (reject ? "rejection" : "fulfillment"), async () => {
    const it = await completed();
    const log = [], gate1 = gate(), error = {}, later = {};
    const events = [
      watch(log,"return",it.return(gate1.promise)),
      watch(log,"next",it.next(99)),
      watch(log,"throw",it.throw(later)),
    ];
    await Promise.resolve();
    assert.deepEqual(log,[]);
    if (reject) gate1.fail(error);
    else gate1.release(42);
    await Promise.all(events);
    assert.deepEqual(log,[
      reject ? ["return","throw",error] : ["return",done(42)],
      ["next",done(undefined)],
      ["throw","throw",later],
    ]);
    assert.equal(log[2][2],later);
    if (reject) assert.equal(log[0][2],error);
  });
}

test("a second return blocks its own suffix", async () => {
  const it = await completed();
  const first = gate(), second = gate(), log = [];
  const a = watch(log,"first",it.return(first.promise));
  const b = watch(log,"next",it.next());
  const c = watch(log,"second",it.return(second.promise));
  const d = watch(log,"last",it.next());
  first.release(1);
  await Promise.all([a,b]);
  assert.deepEqual(log,[["first",done(1)],["next",done(undefined)]]);
  second.release(2);
  await Promise.all([c,d]);
  assert.deepEqual(log.slice(2),[["second",done(2)],["last",done(undefined)]]);
});

test("reentry from a then getter runs before the thenable job", async () => {
  const it = await completed();
  const log = [];
  let inner;
  const value = {
    get then() {
      log.push("get");
      inner = watch(log,"inner",it.next());
      return function(resolve) {
        assert.equal(this,value);
        log.push("call");
        resolve(7);
        resolve(8);
      };
    },
  };
  const first = watch(log,"return",it.return(value));
  const outer = watch(log,"outer",it.next());
  assert.deepEqual(log,["get"]);
  await Promise.all([first,inner,outer]);
  assert.deepEqual(log,["get","call",["return",done(7)],
    ["inner",done(undefined)],["outer",done(undefined)]]);
});

for (const fresh of [true,false]) {
  test("an abrupt constructor read rejects the " + (fresh ? "unopened" : "completed") + " request", async () => {
    const it = fresh ? empty() : await completed();
    const promise = Promise.resolve(42);
    const reason = {}, log = [];
    let inner;
    Object.defineProperty(promise,"constructor",{
      configurable: true,
      get() {
        assert.equal(this,promise);
        log.push("get");
        inner = watch(log,"inner",it.next());
        throw reason;
      },
    });
    // The request is rejected before return gives us the promise.
    // Only the inner handler was registered when the queue drained.
    const returned = it.return(promise);
    assert.deepEqual(log,["get"]);
    const first = watch(log,"return",returned);
    const last = watch(log,"outer",it.next());
    assert.deepEqual(log,["get"]);
    await Promise.all([first,inner,last]);
    assert.deepEqual(log,["get",["inner",done(undefined)],
      ["return","throw",reason],["outer",done(undefined)]]);
    assert.equal(log[2][2],reason);
    // Await would itself re-read the poisoned constructor.
    delete promise.constructor;
    assert.equal(await promise,42);
  });
}
