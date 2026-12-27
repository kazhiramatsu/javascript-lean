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

// A5 observes a getter removing itself before the store. A6 introduces
// a shadowing var in a direct eval. Pin each first guard separately.
const expressions = "test/language/expressions/";
const compound = expressions + "compound-assignment/S11.13.2_";
const assignments = [6,2,2,3,1,16,2,2,1,1,6];
const shadows = [12,5,3,4,4,8,4,4,1,5,5];
function getter(profile,base,expected) {
  for (const [i,place] of ["scope","scope","innerScope"].entries()) {
    records.set(base + "_T" + (i+1) + ".js",{profile,access:place + ".x",
      expected, actual:undefined, visible:i === 0 ? undefined : place});
  }
}
for (const [i,expected] of assignments.entries()) {
  getter("compoundEnv",compound + "A5." + (i+1),expected);
  records.set(compound + "A6." + (i+1) + "_T1.js",
    { profile:"compoundEnv", access:"innerX", expected:2, actual:shadows[i] });
}
for (const [path,expected] of [["postfix-decrement/S11.3.2",1],["postfix-increment/S11.3.1",3],
    ["prefix-decrement/S11.4.5",1],["prefix-increment/S11.4.4",3]]) {
  getter("updateEnv",expressions + path + "_A5",expected);
}

export function environmentProfile(path) {
  const info = records.get(path);
  return info && (info.profile ?? "assignmentEnv");
}
export function environmentFiles(profile) {
  return [...records.keys()].filter(path => environmentProfile(path) === profile).sort();
}
export const environmentChange = path => records.get(path);

export function validateEnvironment(row,profile = "assignmentEnv") {
  assert.ok(records.has(row.path),row.path);
  assert.equal(environmentProfile(row.path),profile,row.path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes],
    ["positive",null,[],["noStrict"],["sloppy"]],row.path);
  assert.deepEqual([row.includes,row.harness],[[],["assert.js","sta.js"]],row.path);
}

function firstGuard({ access,expected,actual }) {
  return "#1: " + access + " === " + expected + ". Actual: " + actual;
}

// Generate only a numeric literal or undefined from the fixed records.
// The proof independently reconstructs the first guard from the source.
export function environmentReplay(template,row,profile = "assignmentEnv") {
  validateEnvironment(row,profile);
  const data = environmentChange(row.path);
  const message = firstGuard(data);
  assert.match(message,/^#1: [A-Za-z.]+ === (?:undefined|[0-9]{1,2})\. Actual: (?:undefined|[0-9]{1,2})$/);
  assert.ok(data.actual === undefined || (Number.isSafeInteger(data.actual) && data.actual >= 1 && data.actual <= 12));
  assert.equal(template.split("OBSERVED_VALUE").length,2);
  assert.equal(template.split("OBSERVED_MESSAGE").length,2);
  return template.replace("OBSERVED_VALUE",data.actual === undefined ? ".undef" : "GeneratorMeta.num " + data.actual)
    .replace("OBSERVED_MESSAGE",JSON.stringify(message));
}

export function observeEnvironment(row,source,ctx,profile = "assignmentEnv") {
  validateEnvironment(row,profile);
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
    assert.equal(receiver.x,records.get(path).expected,path);
  }
  return 1;
}
