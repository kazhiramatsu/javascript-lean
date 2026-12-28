// The ES2025 step skips the finite upper bound. In the draft the
// receiver is closed with RangeError before GetIteratorDirect at 2^53.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const kinds = {
  iteratorDraftEffects: "argument-effect-order",
  iteratorDraftGetter: "argument-validation-failure-closes-underlying",
  iteratorDraftLimit: "limit-rangeerror",
};
export const iteratorEdition = p => Object.hasOwn(kinds,p);

export function validateIteratorEdition(row,profile) {
  assert.ok(iteratorEdition(profile));
  const {path} = row;
  const method = path.split("/").at(-2);
  assert.ok(method === "drop" || method === "take",path);
  assert.equal(path,"test/built-ins/Iterator/prototype/"+method+"/"+kinds[profile]+".js");
  const extra = profile === "iteratorDraftEffects" ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["iterator-helpers"],extra,["assert.js","sta.js",...extra]],path);
  return method;
}

function record(ctx,method) {
  // Install the observer in a second fresh realm only. The original
  // Script and its harness must first fail without instrumentation.
  return new Script(`(() => {
    const events = [];
    const proto = Iterator.prototype;
    const {apply} = Reflect;
    const name = ${JSON.stringify(method)};
    proto[name] = new Proxy(proto[name],{
      apply(fn,receiver,args) {
        const first = !args.length ? "omitted" : args[0] === null ? "null"
          : typeof args[0] === "object" ? "object" : String(args[0]);
        try {
          const out = apply(fn,receiver,args);
          events.push([first,"normal"]);
          return out;
        } catch (err) {
          events.push([first,err.constructor === RangeError ? "RangeError"
            : err.constructor === TypeError ? "TypeError"
            : err.constructor === Test262Error ? err.message : "other"]);
          throw err;
        }
      }
    });
    return () => JSON.stringify(events);
  })()`).runInContext(ctx,{ timeout:1000 });
}

const bound = String(2 ** 53);
const expected = {
  iteratorDraftEffects: [["object","normal"],["object","TypeError"],["object","normal"]],
  iteratorDraftGetter: [["omitted","RangeError"],["NaN","RangeError"],[bound,"next should not be read"]],
  iteratorDraftLimit: [["0","normal"],["-0.5","normal"],["null","normal"],
    [String(Number.MAX_SAFE_INTEGER),"normal"],["Infinity","normal"],["-1","RangeError"],
    ["omitted","RangeError"],["undefined","RangeError"],["NaN","RangeError"],[bound,"normal"]],
};

function checkCase({row,profile,source},harness,mode,instrument) {
  const method = validateIteratorEdition(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  const ctx = scriptContext();
  for (const key of row.harness) {
    const src = harness.get(key);
    assert.equal(sha256(src),helpers.get(key),key);
    new Script(src,{filename:key}).runInContext(ctx,{timeout:1000});
  }
  const read = expr => new Script(expr).runInContext(ctx,{timeout:1000});
  const error = read("Test262Error");
  const events = instrument ? record(ctx,method) : null;
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const original = new Script(text,{ filename:path });
  const message = profile === "iteratorDraftGetter"
    ? "Expected a RangeError but got a Test262Error"
    : "Expected a RangeError to be thrown but no exception was thrown at all";
  assert.throws(() => original.runInContext(ctx,{timeout:1000}),
    e => e?.constructor === error && e instanceof error && e.message === message,path);
  if (events) assert.deepEqual(JSON.parse(events()),expected[profile],path);
  if (profile === "iteratorDraftEffects")
    assert.deepEqual(Array.from(read("effects")),["ToNumber limit","get next"],path);
  if (profile === "iteratorDraftGetter") assert.equal(read("closed"),false,path);
}

export function observeIteratorEdition(cases,harness) {
  let n = 0;
  for (const item of cases) {
    for (const mode of item.row.modes) {
      checkCase(item,harness,mode,false);
      checkCase(item,harness,mode,true);
      n++;
    }
  }
  return n;
}
