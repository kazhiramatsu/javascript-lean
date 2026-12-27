// A saved Environment Record survives an intervening deletion, definition
// or direct eval. These engine observations do not assume a cause inside V8.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const root = "test/language/expressions/assignment/S11.13.1_";
const inputs = [
  ["A5_T1","scope.x",2,undefined],
  ["A5_T2","scope.x",2,undefined,"scope"],
  ["A5_T3","innerScope.x",2,undefined,"innerScope"],
  ["A6_T1","innerX",undefined,1],
  ["A6_T2","innerX",2,1],
  ["A6_T3","scope.x",2,1],
];
const records = new Map(inputs.map(([name,access,expected,actual,visible]) =>
  [root + name + ".js",{ access,expected,actual,visible }]));
export const environmentPaths = Object.freeze([...records.keys()].sort());
export const environmentChange = path => records.get(path);

export function validateEnvironment(row) {
  assert.ok(records.has(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes],
    ["positive",null,[],["noStrict"],["sloppy"]],row.path);
  assert.deepEqual([row.includes,row.harness],[[],["assert.js","sta.js"]],row.path);
}

function firstGuard({ access,expected,actual }) {
  return "#1: " + access + " === " + expected + ". Actual: " + actual;
}

// Both expressions are drawn only from the six fixed observations above.
// The proof independently reconstructs the first guard from the source.
export function environmentReplay(template,row) {
  validateEnvironment(row);
  const data = environmentChange(row.path);
  const message = firstGuard(data);
  assert.match(message,/^#1: [A-Za-z.]+ === (?:undefined|2)\. Actual: (?:undefined|1)$/);
  assert.ok(data.actual === undefined || data.actual === 1);
  assert.equal(template.split("OBSERVED_VALUE").length,2);
  assert.equal(template.split("OBSERVED_MESSAGE").length,2);
  return template.replace("OBSERVED_VALUE",data.actual === undefined ? ".undef" : "GeneratorMeta.num 1")
    .replace("OBSERVED_MESSAGE",JSON.stringify(message));
}

export function observeEnvironment(row,source,ctx) {
  validateEnvironment(row);
  const { path } = row;
  const { visible } = records.get(path);
  const message = firstGuard(records.get(path));
  const error = ctx.Test262Error;
  for (const name of ["x","innerScope","outerScope","scope"]) assert.ok(!(name in ctx),path);
  const script = new Script(source,{ filename: path });
  assert.throws(() => script.runInContext(ctx,{timeout:1000}),
    e => e?.constructor === error && e instanceof error && e.message === message,path);
  if (visible) {
    assert.deepEqual(Reflect.ownKeys(ctx[visible]),[],path);
    assert.equal("x" in ctx[visible],false,path);
    const receiver = visible === "scope" ? ctx : ctx.outerScope;
    assert.ok(Object.hasOwn(receiver,"x"),path);
    assert.equal(receiver.x,2,path);
  }
  return 1;
}
